import Langlands.Endoscopy.TransferFactor.SplittingProduct
import Langlands.Endoscopy.TransferFactor.SplittingInvariant
import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.FlagCoreLinear

/-! # Point and lattice comparisons for the splitting invariant -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Splitting

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

local notation "b" => algebraBaseMap F K
local notation "BC" => GroupScheme.baseChange b
local notation "BTC" => CommGroupScheme.baseChange b
local notation "coeff" => CommAlgCat.of F K

variable {G H : GroupScheme (Spec (CommRingCat.of F))}

theorem basePoints_left (x : rationalPoints ((BC).obj G)) :
    (basePoints F K G x).left = x.left ≫ CategoryTheory.Limits.pullback.fst G.X.hom b := by
  rw [basePoints, MulEquiv.trans_apply]
  refine (Lie.affineBaseChangeEquiv_left F K G K _).trans ?_
  change (𝟙 _ ≫ x.left) ≫ _ = _
  rw [Category.id_comp]

theorem basePoints_map (f : G ⟶ H) (x : rationalPoints ((BC).obj G)) :
    basePoints F K H (rationalPoints.map ((BC).map f) x) =
      affinePointsTarget G f coeff (basePoints F K G x) := by
  rw [basePoints, basePoints, MulEquiv.trans_apply, MulEquiv.trans_apply]
  change Lie.affineBaseChangeEquiv F K H K
    ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫
      x ≫ ((BC).map f).hom.hom) = _
  rw [← Category.assoc]
  exact Lie.affineBaseChangeEquiv_target F K f _

theorem smul_target (f : G ⟶ H) (σ : K ≃ₐ[F] K) (x : affinePoints G coeff) :
    σ • affinePointsTarget G f coeff x = affinePointsTarget G f coeff (σ • x) := by
  change _ ≫ (x ≫ f.hom.hom) = (_ ≫ x) ≫ f.hom.hom
  rw [Category.assoc]

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Evaluate a geometric cocharacter on the identity test object. -/
def eval (ν : cocharacterLattice ((BTC).obj T)) (c : Kˣ) : affinePoints T.toGrp coeff :=
  basePoints F K T.toGrp ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c ≫
    (CommGroupScheme.groupHom ν).hom.hom)

theorem gm_self (c : Kˣ) :
    (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K).hom ≫
      (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c =
      (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm c := by
  let e := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c
  apply (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).injective
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (Gm.pointsEquiv _ _ (e.hom ≫ x)).val = c.val
  rw [Gm.pointsEquiv_naturality]
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (((𝟙 (Spec (CommRingCat.of K))) : Spec (CommRingCat.of K) ⟶ _).appTop.hom (Gm.pointsEquiv _ _ x).val) = _
  have he := congrArg Units.val ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).apply_symm_apply c)
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom (Gm.pointsEquiv _ _ x).val = c.val at he
  simpa using he

theorem eval_eq (ν : cocharacterLattice ((BTC).obj T)) (c : Kˣ) :
    eval T ν c = WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) K c := by
  let e := Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso K
  let x := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of K)))).symm c
  rw [eval, basePoints, MulEquiv.trans_apply]
  change Lie.affineBaseChangeEquiv F K T.toGrp K (e.hom ≫ x ≫ _) = _
  rw [← Category.assoc, gm_self]
  rfl

theorem smul_left (σ : K ≃ₐ[F] K) (x : affinePoints G coeff) :
    (σ • x).left = galoisBaseMap F K σ ≫ x.left := rfl

theorem eval_left (ν : cocharacterLattice ((BTC).obj T)) (c : Kˣ) :
    (eval T ν c).left = (TorusPointsTensorGalois.unitsPointEquiv K (Additive.ofMul c)).toMul.left ≫
      (CommGroupScheme.groupHom ν).hom.hom.left ≫ CategoryTheory.Limits.pullback.fst T.X.hom b := by
  rw [eval, basePoints_left, Over.comp_left, Category.assoc]
  rfl

theorem smul_eval (σ : K ≃ₐ[F] K) (ν : cocharacterLattice ((BTC).obj T)) (c : Kˣ) :
    σ • eval T ν c = eval T (cocharacterLattice.galoisRepresentation F K T σ ν)
      (Units.map σ.toMonoidHom c) := by
  apply Over.OverMorphism.ext
  rw [smul_left, eval_left, eval_left, cocharacterLattice.galoisRepresentation_apply,
    cocharacterLattice.groupHom_transport]
  exact (TorusPointsTensorGalois.transportEvaluation_left F K T.toGrp
    (CommGroupScheme.groupHom ν) σ (Additive.ofMul c)).symm

variable [IsAffineHom G.X.hom]

local instance : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable (d : GaloisPinningData F K G)

/-- Cocharacters of the pinned torus are determined by their values on the field. -/
theorem eval_ext [Infinite K] {ν ν₂ : cocharacterLattice d.toSplitPinning.torus}
    (h : ∀ c : Kˣ, eval d.torus ν c = eval d.torus ν₂ c) : ν = ν₂ := by
  apply d.rootDatum.toLinearMap.flip.toPerfPair.injective
  apply LinearMap.ext
  intro χ
  change d.rootDatum.toLinearMap χ ν = d.rootDatum.toLinearMap χ ν₂
  rw [d.isRootDatum.1]
  apply FlagCore.eq_of_forall_zpow_eq (k := K)
  intro c
  have he : d.toSplitPinning.torusCocharacterPoint ν c =
      d.toSplitPinning.torusCocharacterPoint ν₂ c := (basePoints F K d.torus.toGrp).injective (h c)
  have hχ := congrArg (d.toSplitPinning.charEval χ) he
  rw [SplitPinning.charEval_torusCocharacterPoint, SplitPinning.charEval_torusCocharacterPoint] at hχ
  exact hχ

variable {T}
local notation "pin" => d.toSplitPinning

/-- The pinned torus viewed inside the coefficient points. -/
def embed : rationalPoints (pin).torus.toGrp →* affinePoints G coeff :=
  (basePoints F K G).toMonoidHom.comp (rationalPoints.map (pin).inclusion)

theorem embed_apply (x : rationalPoints (pin).torus.toGrp) :
    embed d x = affinePointsTarget d.torus.toGrp d.inclusion coeff
      (basePoints F K d.torus.toGrp x) := basePoints_map d.inclusion x

theorem eval_comp (ν : cocharacterLattice (pin).torus) (e : (pin).torus ≅ (BTC).obj T)
    (c : Kˣ) :
    eval T (ν ≫ e.hom) c = basePoints F K T.toGrp (rationalPoints.map
      (CommGroupScheme.groupHom e.hom) ((basePoints F K d.torus.toGrp).symm (eval d.torus ν c))) := by
  rw [eval, eval, MulEquiv.symm_apply_apply, rationalPoints.map_apply,
    Category.assoc]
  rfl

variable {i : T.toGrp ⟶ G} {h h' : affinePoints G (CommAlgCat.of F K)}
    {e e' : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}

theorem conjugating (he : IsConjugatingIso d i h e) (x : rationalPoints (pin).torus.toGrp) :
    affinePointsTarget T.toGrp i coeff (basePoints F K T.toGrp
      (rationalPoints.map (CommGroupScheme.groupHom e.hom) x)) = h * embed d x * h⁻¹ := by
  rw [← basePoints_map]
  simp only [rationalPoints.map_apply, Category.assoc]
  exact he x

theorem conjugating_eval (he : IsConjugatingIso d i h e)
    (ν : cocharacterLattice (pin).torus) (c : Kˣ) :
    affinePointsTarget T.toGrp i coeff (eval T (ν ≫ e.hom) c) =
      h * affinePointsTarget d.torus.toGrp d.inclusion coeff (eval d.torus ν c) * h⁻¹ := by
  rw [eval_comp d, conjugating d he, embed_apply, MulEquiv.apply_symm_apply]

theorem torus_commute (x y : rationalPoints (pin).torus.toGrp) :
    Commute (embed d x) (embed d y) := (Commute.all x y).map (embed d)

theorem conj_embed (g : normalizerPoints (pin).inclusion) (x : rationalPoints (pin).torus.toGrp) :
    basePoints F K G g.val * embed d x * (basePoints F K G g.val)⁻¹ =
      embed d (rationalPoints.map (CommGroupScheme.groupHom
        (normalizingAut (pin).inclusion g).hom) x) := by
  have hconj := congrArg (basePoints F K G) ((pin).conj_map_inclusion g x)
  rw [map_mul, map_mul, map_inv] at hconj
  exact hconj

theorem conjugating_eval_normalizer (he : IsConjugatingIso d i h e)
    (g : normalizerPoints (pin).inclusion) (ν : cocharacterLattice (pin).torus) (c : Kˣ) :
    affinePointsTarget T.toGrp i coeff (eval T
      (ν ≫ (normalizingAut (pin).inclusion g).hom ≫ e.hom) c) =
      h * (basePoints F K G g.val *
        affinePointsTarget d.torus.toGrp d.inclusion coeff (eval d.torus ν c) *
          (basePoints F K G g.val)⁻¹) * h⁻¹ := by
  rw [← Category.assoc, eval_comp d, conjugating d he]
  let τ := normalizingAut (pin).inclusion g
  have he' := eval_comp (T := d.torus) d ν τ c
  rw [he', MulEquiv.symm_apply_apply]
  have hc := conj_embed d g ((basePoints F K d.torus.toGrp).symm (eval d.torus ν c))
  rw [embed_apply d ((basePoints F K d.torus.toGrp).symm _), MulEquiv.apply_symm_apply] at hc
  exact congrArg (fun z => h * z * h⁻¹) hc.symm

local instance : Mono (pin).inclusion.hom.hom.left := (pin).isMaximalTorus.2.1.mono

theorem eval_injective [Infinite K] {ν ν₂ : cocharacterLattice ((BTC).obj T)}
    (e : (pin).torus ≅ (BTC).obj T) (he : ∀ c : Kˣ, eval T ν c = eval T ν₂ c) : ν = ν₂ := by
  apply (cancel_mono e.inv).mp
  apply eval_ext d
  intro c
  apply (basePoints F K d.torus.toGrp).symm.injective
  have hec := congrArg ((basePoints F K T.toGrp).symm) (he c)
  simp only [eval, MulEquiv.symm_apply_apply] at hec ⊢
  rw [comp_groupHom_comp, comp_groupHom_comp, hec]

omit [IsAffineHom G.X.hom] in
theorem target_injective (hi : IsMaximalTorus i) :
    Function.Injective (affinePointsTarget T.toGrp i coeff) := by
  let := hi.2.1.mono
  intro x y hxy
  apply Over.OverMorphism.ext
  apply (cancel_mono i.hom.hom.left).mp
  exact congrArg (fun z => z.left) hxy

private theorem conj_factor {A : Type*} [Group A] {a a' n t x : A}
    (h : a⁻¹ * a' = n * t) (hc : Commute t x) :
    a' * x * a'⁻¹ = a * (n * x * n⁻¹) * a⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul.mp h, mul_inv_rev, mul_inv_rev, ← mul_assoc,
    mul_assoc a (n * t) x, mul_assoc n t x, hc.eq]
  group

theorem cocharacter_transport [Infinite K] (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (σ : K ≃ₐ[F] K) (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h') = basePoints F K G g.val * embed d t)
    (ν : cocharacterLattice (pin).torus) :
    cocharacterLattice.galoisRepresentation F K T σ (ν ≫ e'.hom) =
      cocharacterLattice.galoisRepresentation F K d.torus σ ν ≫
        (normalizingAut (pin).inclusion g).hom ≫ e.hom := by
  apply eval_injective d e
  intro c
  obtain ⟨a, rfl⟩ := (Units.mapEquiv σ.toMulEquiv).surjective c
  change eval T _ (Units.map σ.toMonoidHom a) = eval T _ (Units.map σ.toMonoidHom a)
  apply target_injective hi
  rw [← smul_eval, ← smul_target, conjugating_eval d he', conjugating_eval_normalizer d he,
    ← smul_eval, smul_mul', smul_mul', smul_inv', smul_target]
  apply conj_factor hg
  have hc := torus_commute d t ((basePoints F K d.torus.toGrp).symm
    (σ • eval d.torus ν a))
  rw [embed_apply d ((basePoints F K d.torus.toGrp).symm _), MulEquiv.apply_symm_apply] at hc
  exact hc

theorem pairing_comp (ν : cocharacterLattice (pin).torus)
    (f : (pin).torus ⟶ (BTC).obj T) (χ : splitCharacters F K T) :
    d.rootDatum.toLinearMap (f ≫ χ) ν = latticePairing ((BTC).obj T) χ (ν ≫ f) := by
  rw [d.isRootDatum.1, latticePairing_apply, latticePairing_apply, Category.assoc]

theorem character_transport [Infinite K] (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (σ : K ≃ₐ[F] K) (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h') = basePoints F K G g.val * embed d t)
    (χ : splitCharacters F K T) :
    characterLattice.galoisRepresentation F K d.torus σ (e'.hom ≫ χ) =
      (normalizingAut (pin).inclusion g).hom ≫ e.hom ≫
        characterLattice.galoisRepresentation F K T σ χ := by
  apply d.rootDatum.toLinearMap.toPerfPair.injective
  apply LinearMap.ext
  intro ν
  change d.rootDatum.toLinearMap _ ν = d.rootDatum.toLinearMap _ ν
  let ρ := cocharacterLattice.galoisRepresentation F K d.torus
  have hh : ρ σ (ρ σ⁻¹ ν) = ν := by
    change (ρ σ * ρ σ⁻¹) ν = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  let ν' := ρ σ⁻¹ ν
  have hν : cocharacterLattice.galoisRepresentation F K d.torus σ ν' = ν := hh
  rw [← hν, ← Category.assoc, pairing_comp d, ← cocharacter_transport d hi he he' σ g t hg,
    latticePairing_galoisRepresentation, ← pairing_comp d, d.isRootDatum.1,
    latticePairing_galoisRepresentation]

variable [LocallyOfFiniteType G.X.hom]

theorem root_transport [Infinite K] (hi : IsMaximalTorus i)
    (he : IsConjugatingIso d i h e) (he' : IsConjugatingIso d i h' e')
    (σ : K ≃ₐ[F] K) (g : normalizerPoints (pin).inclusion) (t : rationalPoints (pin).torus.toGrp)
    (hg : h⁻¹ * (σ • h') = basePoints F K G g.val * embed d t)
    (w : (pin).rootDatum.weylGroup) (hw : weylAction (pin).inclusion g = w.val.weightEquiv)
    (j : d.rootIndex) :
    characterLattice.galoisRepresentation F K T σ (transportedRoot d e' j) =
      transportedRoot d e (w.val.indexEquiv ((d.galoisAction σ).indexEquiv j)) := by
  have hr := character_transport d hi he he' σ g t hg (transportedRoot d e' j)
  unfold transportedRoot at hr ⊢
  rw [Iso.hom_inv_id_assoc] at hr
  apply (cancel_epi e.hom).mp
  rw [Iso.hom_inv_id_assoc]
  apply (cancel_epi (normalizingAut (pin).inclusion g).hom).mp
  rw [← hr, RootPairing.Equiv.root_indexEquiv_eq_smul]
  change _ = _ ≫ w.val.weightEquiv _
  rw [← hw]
  change _ = (normalizingAut (pin).inclusion g).hom ≫
    (normalizingAut (pin).inclusion g).inv ≫ _
  rw [Iso.hom_inv_id_assoc, RootPairing.Equiv.root_indexEquiv_eq_smul]
  rfl

end Langlands.Endoscopy.TransferFactor.Splitting
