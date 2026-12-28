import Langlands.Endoscopy.Weighted.FacetSplitSubsystem
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms
import Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion
import Langlands.Endoscopy.Weighted.FacetSplitCocharacterWeights
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.EndomorphismFixedSubgroup

/-! # Standard geometric gradings in good residue characteristic from the pieces -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard Opposite
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 40000

variable {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance assemblyAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

namespace SplitChart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} (S : SplitChart R k)

/-- The automorphism `lift ϑ ∘ Ad g` on geometric points. -/
theorem autPoints_lift_mul_innerAut (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    (g x : GeometricLie.Points kbar S.G) :
    S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑ * S.innerAut g) x =
      S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑ) (g * x * g⁻¹) := by
  rw [autPoints_mul, autPoints_innerAut]

/-- The automorphism `lift ϑ ∘ Ad g` on the geometric Lie kernel. -/
theorem autLie_lift_mul_innerAut (ϑ : S.p.toSplitPinning.basedRootDatumAut)
    (g : GeometricLie.Points kbar S.G) (X : Additive (lieKernel S.G kbar)) :
    S.autLie (S.p.toSplitPinning.basedRootDatumAutLift ϑ * S.innerAut g) X =
      S.autLie (S.p.toSplitPinning.basedRootDatumAutLift ϑ) (adjoint S.G kbar g X) := by
  rw [autLie_mul, autLie_innerAut]

/-- An automorphism moving torus points through a lattice automorphism `e`: its iterates
move them through the powers of `e`. -/
theorem autPoints_iterate_point {α : Aut (extG S.G)} {e : D.X ≃ₗ[ℤ] D.X}
    (hα : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints α (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (e χ)) h')
    (n : ℕ) (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      (S.autPoints α)^[n] (S.point h) = S.point h' ∧
      ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
        Lie.characterValue (S.L.weight ((e ^ n) χ)) h' := by
  induction n generalizing h with
  | zero => exact ⟨h, rfl, fun χ => rfl⟩
  | succ n ih =>
    obtain ⟨h₁, e₁, c₁⟩ := hα h
    obtain ⟨h₂, e₂, c₂⟩ := ih h₁
    refine ⟨h₂, ?_, fun χ => ?_⟩
    · rw [Function.iterate_succ_apply, e₁, e₂]
    · rw [c₁ χ, c₂ (e χ), pow_succ]
      rfl

/-- An automorphism acting on coordinates through `f`: its iterates act through the
iterates of `f`. -/
theorem autLie_iterate_expand {α : Aut (extG S.G)} {f : Residues R k → Residues R k}
    (hα : ∀ z : Residues R k, S.autLie α (S.expand z) = S.expand (f z)) (n : ℕ)
    (z : Residues R k) : (S.autLie α)^[n] (S.expand z) = S.expand (f^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hα, ih]

/-- Two automorphisms agreeing on torus points and on coordinate vectors are equal, by the
rigidity of split coordinates. -/
theorem eq_of_autPoints_autLie (hRig : SplitRigidityStatement.{i,x,y,r})
    {α₁ α₂ : Aut (extG S.G)}
    (hT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      S.autPoints α₁ (S.point h) = S.autPoints α₂ (S.point h))
    (hL : ∀ z : Residues R k, S.autLie α₁ (S.expand z) = S.autLie α₂ (S.expand z)) :
    α₁ = α₂ := by
  have h₁ := hRig S (α₂⁻¹ * α₁)
    (fun h => by rw [autPoints_mul, hT, ← autPoints_mul, inv_mul_cancel, autPoints_one])
    (fun z => by rw [autLie_mul, hL, ← autLie_mul, inv_mul_cancel, autLie_one])
  exact (inv_mul_eq_one.mp h₁).symm

/-- An automorphism acting on torus points through `e` and on coordinates through `f`
has order dividing `m` when `e ^ m = 1` and `f^[m] = id`. -/
theorem pow_eq_one_of_iterate (hRig : SplitRigidityStatement.{i,x,y,r})
    {α : Aut (extG S.G)} {e : D.X ≃ₗ[ℤ] D.X} {f : Residues R k → Residues R k}
    (hαT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints α (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (e χ)) h')
    (hαL : ∀ z : Residues R k, S.autLie α (S.expand z) = S.expand (f z))
    {m : ℕ} (he : e ^ m = 1) (hf : f^[m] = id) : α ^ m = 1 := by
  refine S.eq_of_autPoints_autLie hRig (fun h => ?_) (fun z => ?_)
  · obtain ⟨h', e₁, c₁⟩ := S.autPoints_iterate_point hαT m h
    rw [autPoints_pow, e₁, autPoints_one]
    congr 1
    refine S.torus_ext fun χ => ?_
    have hχ : (e ^ m) χ = χ := by rw [he]; rfl
    have c := c₁ χ
    rw [hχ] at c
    exact c.symm
  · rw [autLie_pow, S.autLie_iterate_expand hαL, hf, autLie_one]
    rfl

/-- An automorphism moving torus points through a lattice automorphism `e` fixes the
cocharacter of every linear form `w` invariant under `e`. -/
theorem cocharacterHom_comp_of_torus {α : Aut (extG S.G)} {e : D.X ≃ₗ[ℤ] D.X}
    (hα : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints α (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (e χ)) h')
    (w : D.X →ₗ[ℤ] ℤ) (hw : ∀ χ, w (e χ) = w χ) :
    S.cocharacterHom w ≫ α.asIso.hom = S.cocharacterHom w := by
  let β := Lie.affineBaseChangeEquiv k kbar S.G kbar
  let : Smooth (Gm (Spec (CommRingCat.of kbar))).toGrp.X.hom := isSplitTorus_gm.smooth
  let : IsReduced (Gm (Spec (CommRingCat.of kbar))).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field kbar _
      (Gm (Spec (CommRingCat.of kbar))).toGrp.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  let e₀ : (algSpec (CommRingCat.of kbar)).obj
      (op (CommAlgCat.of (CommRingCat.of kbar) kbar)) ⟶
        Over.mk (𝟙 (Spec (CommRingCat.of kbar))) :=
    Over.homMk (𝟙 _) (by simp [algSpec_obj_hom, Algebra.algebraMap_self]; rfl)
  let h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar :=
    (e₀ ≫ z) ≫ (CommGroupScheme.groupHom (S.cocharacter w)).hom.hom
  obtain ⟨h', e₁, c₁⟩ := hα h
  have hh : h' = h := by
    refine S.torus_ext fun χ => ?_
    obtain ⟨χ', rfl⟩ := e.surjective χ
    rw [← c₁ χ']
    have hc : S.cocharacter w ≫ S.L.weight χ' = S.cocharacter w ≫ S.L.weight (e χ') := by
      apply (gmEndEquiv kbar).injective
      change latticePairing S.p.toSplitPinning.torus (S.L.weight χ') (S.cocharacter w) =
        latticePairing S.p.toSplitPinning.torus (S.L.weight (e χ')) (S.cocharacter w)
      rw [latticePairing_cocharacter, latticePairing_cocharacter, hw]
    change Lie.characterValue (S.L.weight χ')
        ((e₀ ≫ z) ≫ (CommGroupScheme.groupHom (S.cocharacter w)).hom.hom) =
      Lie.characterValue (S.L.weight (e χ'))
        ((e₀ ≫ z) ≫ (CommGroupScheme.groupHom (S.cocharacter w)).hom.hom)
    rw [← Lie.characterValue_comp, ← Lie.characterValue_comp, hc]
  rw [hh] at e₁
  simp only [SplitChart.autPoints, SplitChart.point, MulEquiv.symm_apply_apply] at e₁
  have e₂ := congrArg CommaMorphism.left (β.injective e₁)
  apply Over.OverMorphism.ext
  simpa [e₀, h] using e₂

/-- For an automorphism `θ` of order dividing `m` moving torus points through a lattice
automorphism `e`, every `e`-invariant linear form `w` gives a cocharacter of the fixed group
of `θ` whose weight spaces on the coordinates are cut out by the values of `w` on the
roots. -/
theorem exists_fixed_cocharacter_of_torus {m : ℕ} [NeZero m] {ζ : kbar}
    (hζ : IsPrimitiveRoot ζ m) (θ : Aut (extG S.G)) (hθ : θ ^ m = 1)
    {C : GroupScheme (Spec (CommRingCat.of kbar))} (j : C ⟶ extG S.G)
    (hj : (FiniteOrderAction.rootsAction kbar m hζ θ hθ).fixedSubgroup.IsRepresentedBy j)
    {e : D.X ≃ₗ[ℤ] D.X}
    (hα : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints θ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (e χ)) h')
    (w : D.X →ₗ[ℤ] ℤ) (hw : ∀ χ, w (e χ) = w χ) :
    ∃ ν : (Gm (Spec (CommRingCat.of kbar))).toGrp ⟶ C,
      ∀ (n : ℤ) (z : Residues R k),
        ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
            weightSpace (ν ≫ j) (Gm.powerHom (Spec (CommRingCat.of kbar)) n) ↔
          (n ≠ 0 → z.1 = 0) ∧ ∀ a : R, w (D.datum.root a) ≠ n → z.2 a = 0) := by
  have hfix := S.cocharacterHom_comp_of_torus hα w hw
  have hle : SubgroupFunctor.range (S.cocharacterHom w) ≤
      (FiniteOrderAction.rootsAction kbar m hζ θ hθ).fixedSubgroup := by
    rw [FiniteOrderAction.rootsAction_fixedSubgroup hζ θ hθ]
    exact (range_le_endomorphismFixedSubgroup_iff _ _).mpr hfix
  refine ⟨hj.factorHom (S.cocharacterHom w) hle, fun n z => ?_⟩
  rw [hj.factorHom_comp]
  exact S.mem_weightSpace_cocharacter_iff w n z

/-- For an automorphism `θ` of order dividing `m` acting on coordinates through `f`, the
coordinate vector of `z` lies in the grade `n` of the action of the `m`-th roots of unity
exactly when `f z = ζ ^ n • z`. -/
theorem symm_expand_mem_grade_iff (hRG : RootsGradeStatement.{r}) {m : ℕ} [NeZero m]
    {ζ : kbar} (hζ : IsPrimitiveRoot ζ m) {θ : Aut (extG S.G)} (hθ : θ ^ m = 1)
    {f : Residues R k → Residues R k}
    (hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (f z)) (n : ℤ)
    (z : Residues R k) :
    (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
        GradedNilpotent.grade (FiniteOrderAction.rootsAction kbar m hζ θ hθ) (n : ZMod m) ↔
      f z = ζ ^ n • z := by
  rw [hRG hζ θ hθ n]
  have e : Lie.targetMapLinear θ.asIso.hom kbar
      ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z)) =
        (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.autLie θ (S.expand z)) := by
    simp only [SplitChart.autLie, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [e, hθL, show ζ ^ n • (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) =
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand (ζ ^ n • z)) by
    simp only [map_smul]]
  exact (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm.injective.eq_iff.trans
    S.expand.injective.eq_iff

/-- The torus half of the Frobenius relation: let `c` be an automorphism with
`c (σ x) = σ (θ x)` on geometric points. When `θ` and `φ` move torus points through lattice
automorphisms `eθ` and `eφ` with `eφ ∘ eθ = eθ ^ q ∘ eφ`, the automorphisms `φ ∘ c` and
`θ ^ q ∘ φ` agree on torus points. -/
theorem autPoints_mul_conj_point (σ : Gal(kbar/k)) {θ φ c : Aut (extG S.G)}
    {eθ eφ : D.X ≃ₗ[ℤ] D.X} {q : ℕ}
    (hcT : ∀ x : GeometricLie.Points kbar S.G, S.autPoints c (σ • x) = σ • S.autPoints θ x)
    (hθT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints θ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (eθ χ)) h')
    (hφT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints φ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (eφ χ)) h')
    (hwt : ∀ χ : D.X, eφ (eθ χ) = (eθ ^ q) (eφ χ))
    (h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    S.autPoints (φ * c) (S.point h) = S.autPoints (θ ^ q * φ) (S.point h) := by
  obtain ⟨h₁, e₁, c₁⟩ := hθT (S.torusGalois σ⁻¹ h)
  obtain ⟨h₃, e₃, c₃⟩ := hφT (S.torusGalois σ h₁)
  obtain ⟨h₄, e₄, c₄⟩ := hφT h
  obtain ⟨h₅, e₅, c₅⟩ := S.autPoints_iterate_point hθT q h₄
  have hL : S.autPoints (φ * c) (S.point h) = S.point h₃ := by
    conv_lhs => rw [← S.torusGalois_torusGalois_inv σ h]
    rw [← smul_point, S.autPoints_mul φ c, hcT, e₁, smul_point, e₃]
  have hR : S.autPoints (θ ^ q * φ) (S.point h) = S.point h₅ := by
    rw [autPoints_mul, e₄, autPoints_pow, e₅]
  rw [hL, hR]
  congr 1
  refine S.torus_ext fun χ => ?_
  obtain ⟨χ₁, rfl⟩ := eφ.surjective χ
  obtain ⟨χ₂, rfl⟩ := eθ.surjective χ₁
  rw [← c₃, hwt, ← c₅, ← c₄]
  refine Units.ext ?_
  rw [characterValue_torusGalois, ← c₁, characterValue_torusGalois]
  exact σ.apply_symm_apply _

/-- A coordinate vector is the Galois image of the coordinate vector of its `σ⁻¹`-image. -/
theorem expand_eq_smul_expand (hS : S.Rational) (σ : Gal(kbar/k)) (z : Residues R k) :
    S.expand z = σ • S.expand (galoisResidues σ⁻¹ z) := by
  rw [smul_expand hS, galoisResidues_inv]

/-- The Galois conjugate of `θ` by `σ` acts on coordinates through `σ ∘ fθ ∘ σ⁻¹` when `θ`
acts through `fθ`. -/
theorem autLie_galoisConjAut_expand (hS : S.Rational) (σ : Gal(kbar/k)) {θ : Aut (extG S.G)}
    {fθ : Residues R k → Residues R k}
    (hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (fθ z)) (z : Residues R k) :
    S.autLie (GeometricAut.galoisConjAut S.G σ θ) (S.expand z) =
      S.expand (galoisResidues σ (fθ (galoisResidues σ⁻¹ z))) := by
  rw [S.expand_eq_smul_expand hS σ z, autLie_galoisConjAut, hθL, smul_expand hS]

/-- `θ ^ q ∘ φ` on coordinate vectors, when `θ` and `φ` act through `fθ` and `fφ`. -/
theorem autLie_pow_mul_expand {θ φ : Aut (extG S.G)} {fθ fφ : Residues R k → Residues R k}
    {q : ℕ} (hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (fθ z))
    (hφL : ∀ z : Residues R k, S.autLie φ (S.expand z) = S.expand (fφ z)) (z : Residues R k) :
    S.autLie (θ ^ q * φ) (S.expand z) = S.expand (fθ^[q] (fφ z)) := by
  rw [autLie_mul, hφL, autLie_pow, S.autLie_iterate_expand hθL]

/-- The Lie half of the Frobenius relation: let `c` act on coordinates through
`σ ∘ fθ ∘ σ⁻¹`. When `θ` and `φ` act on coordinates through `fθ` and `fφ` with
`fφ ∘ σ ∘ fθ = fθ ^ q ∘ fφ ∘ σ`, the automorphisms `φ ∘ c` and `θ ^ q ∘ φ` agree on
coordinate vectors. -/
theorem autLie_mul_conj_expand (σ : Gal(kbar/k)) {θ φ c : Aut (extG S.G)}
    {fθ fφ : Residues R k → Residues R k} {q : ℕ}
    (hcL : ∀ z : Residues R k,
      S.autLie c (S.expand z) = S.expand (galoisResidues σ (fθ (galoisResidues σ⁻¹ z))))
    (hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (fθ z))
    (hφL : ∀ z : Residues R k, S.autLie φ (S.expand z) = S.expand (fφ z))
    (hlie : ∀ z : Residues R k,
      fφ (galoisResidues σ (fθ z)) = fθ^[q] (fφ (galoisResidues σ z)))
    (z : Residues R k) :
    S.autLie (φ * c) (S.expand z) = S.autLie (θ ^ q * φ) (S.expand z) := by
  rw [S.autLie_mul φ c, hcL, hφL, hlie, galoisResidues_inv, S.autLie_pow_mul_expand hθL hφL z]

/-- The Frobenius relation for automorphisms: under the hypotheses of
`autPoints_mul_conj_point` and `autLie_mul_conj_expand`, `φ ∘ c = θ ^ q ∘ φ`, by the
rigidity of split coordinates. -/
theorem mul_eq_pow_mul (hRig : SplitRigidityStatement.{i,x,y,r}) (σ : Gal(kbar/k))
    {θ φ c : Aut (extG S.G)} {eθ eφ : D.X ≃ₗ[ℤ] D.X} {fθ fφ : Residues R k → Residues R k}
    {q : ℕ}
    (hcT : ∀ x : GeometricLie.Points kbar S.G, S.autPoints c (σ • x) = σ • S.autPoints θ x)
    (hcL : ∀ z : Residues R k,
      S.autLie c (S.expand z) = S.expand (galoisResidues σ (fθ (galoisResidues σ⁻¹ z))))
    (hθT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints θ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (eθ χ)) h')
    (hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (fθ z))
    (hφT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar,
        S.autPoints φ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (eφ χ)) h')
    (hφL : ∀ z : Residues R k, S.autLie φ (S.expand z) = S.expand (fφ z))
    (hwt : ∀ χ : D.X, eφ (eθ χ) = (eθ ^ q) (eφ χ))
    (hlie : ∀ z : Residues R k,
      fφ (galoisResidues σ (fθ z)) = fθ^[q] (fφ (galoisResidues σ z)))
    : φ * c = θ ^ q * φ :=
  S.eq_of_autPoints_autLie hRig (S.autPoints_mul_conj_point σ hcT hθT hφT hwt)
    (S.autLie_mul_conj_expand σ hcL hθL hφL hlie)

end SplitChart

open SplitChart in
/-- The good-characteristic assembly: the split model, the integral comparison, the tame
generation of the transport data, the rigidity of split coordinates and the eigenspace
description of the grades give a standard geometric cyclic grading. -/
theorem geometricAssemblyGood : GeometricAssemblyGoodStatement.{i,x,y,r,u} := by
  intro hM hReal hGen hRig hRG D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hC hRt hv htame
  obtain ⟨S, hSn, hSr, hSrank⟩ := hM hp hr hC
  have hS : S.Realizes t v := hReal hp hr hC hRt hv htame S hSn hSr
  obtain ⟨τ₀, τ₁, m, ζ, hm0, hmk, hζ, hτ₀, hτ₁, hmul, hact, hwt, hgen, hact₁, hdet, hfrob,
    hfwt⟩ := hGen hRt hv htame
  obtain ⟨ϑ₀, -, g₀, hT₀, hL₀⟩ := hS τ₀
  obtain ⟨ϑF, hϑF, gF, hTF, hLF⟩ := hS (frobeniusOperator k)
  have : NeZero m := ⟨hm0.ne'⟩
  let θ := S.p.toSplitPinning.basedRootDatumAutLift ϑ₀ * S.innerAut g₀
  let φF := S.p.toSplitPinning.basedRootDatumAutLift ϑF * S.innerAut gF
  have hθT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
        S.autPoints θ (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (t.weight τ₀ χ)) h' := fun h => by
    obtain ⟨h', e, c⟩ := hT₀ h
    exact ⟨h', (S.autPoints_lift_mul_innerAut ϑ₀ g₀ _).trans e, c⟩
  have hθL : ∀ z : Residues R k, S.autLie θ (S.expand z) = S.expand (t.act v τ₀ z) :=
    fun z => (S.autLie_lift_mul_innerAut ϑ₀ g₀ _).trans (hL₀ z)
  have hφT : ∀ h : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
      ∃ h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k),
        S.autPoints φF (S.point h) = S.point h' ∧
        ∀ χ : D.X, Lie.characterValue (S.L.weight χ) h =
          Lie.characterValue (S.L.weight (t.weight (frobeniusOperator k) χ)) h' := fun h => by
    obtain ⟨h', e, c⟩ := hTF h
    exact ⟨h', (S.autPoints_lift_mul_innerAut ϑF gF _).trans e, c⟩
  have hφL : ∀ z : Residues R k,
      S.autLie φF (S.expand z) = S.expand (t.act v (frobeniusOperator k) z) :=
    fun z => (S.autLie_lift_mul_innerAut ϑF gF _).trans (hLF z)
  have hfr : ∀ z : Residues R k, t.frobenius (frobeniusOperator k) z =
      t.act v (frobeniusOperator k) (galoisResidues (arithmeticFrobenius k) z) :=
    fun z => t.frobenius_eq_act v (τ := frobeniusOperator k) rfl z
  have horder : θ ^ m = 1 := S.pow_eq_one_of_iterate hRig hθT hθL hwt hact
  have hcomm := S.mul_eq_pow_mul hRig (arithmeticFrobenius k)
    (c := GeometricAut.galoisConjAut S.G (arithmeticFrobenius k) θ)
    (S.autPoints_galoisConjAut _ θ) (S.autLie_galoisConjAut_expand hSr _ hθL) hθT hθL hφT hφL
    hfwt (fun z => by rw [← hfr, ← hfr]; exact hfrob z)
  have hζi : IsPrimitiveRoot ζ⁻¹ m := hζ.inv
  have hmK : (m : (AlgebraicClosure k)) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k)) m]
    exact (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hmk
  obtain ⟨C', j, hrep, hclosed⟩ := endomorphismFixedSubgroup_isClosedRepresentable θ.asIso.hom
  obtain ⟨hCs, -⟩ := Langlands.GroupScheme.finiteOrderFixedReductive (AlgebraicClosure k) (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))) S.G)
    S.p.toSplitPinning.isConnectedReductive θ m hmK horder C' j hrep hclosed
  have : Smooth C'.X.hom := hCs
  have : IsClosedImmersion j.hom.hom.left := hclosed
  have : IsAffineHom C'.X.hom := by
    have h : IsAffineHom (j.hom.hom.left ≫ (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))) S.G).X.hom) := inferInstance
    simpa only [Over.w] using h
  have hfixed : (FiniteOrderAction.rootsAction (AlgebraicClosure k) m hζi θ horder).fixedSubgroup.IsRepresentedBy
      j := by
    rw [FiniteOrderAction.rootsAction_fixedSubgroup hζi θ horder]
    exact hrep
  let Γ : GeometricGrading t v w :=
    { S := S
      norm := hSn
      rational := hSr
      rank := hSrank
      m := m
      unit := hmk
      ζ := ζ⁻¹
      primitive := hζi
      θ := θ
      order := horder
      C := C'
      j := j
      fixed := hfixed
      closed := hclosed
      grade := fun d n hdn z => by
        rw [S.symm_expand_mem_grade_iff hRG hζi horder hθL n z,
          Transport.mem_geometricGrade_iff_act_eq htame hmk hτ₀ hmul hgen hdn z, inv_zpow']
      support := fun d z hz hz0 =>
        Transport.exists_mul_eq_of_mem_geometricGrade htame hτ₁ hact₁ hdet hz hz0
      torus := fun w' hw' =>
        S.exists_fixed_cocharacter_of_torus hζi θ horder j hfixed hθT w' (hw' τ₀ hτ₀)
      twist := ϑF
      twistOrder := hϑF
      conj := gF
      frobeniusLie := fun z => by
        rw [smul_expand hSr, hLF, hfr]
      frobeniusPoints := fun x => by
        rw [← S.autPoints_lift_mul_innerAut, ← S.autPoints_lift_mul_innerAut,
          ← autPoints_galoisConjAut, ← autPoints_mul, ← autPoints_mul]
        exact congrArg (fun α => S.autPoints α (arithmeticFrobenius k • x)) hcomm }
  refine ⟨Γ, ⟨⟨τ₀, hτ₀, fun h => ?_⟩, fun h => ?_⟩⟩
  · obtain ⟨h', e, c⟩ := hθT h
    exact ⟨h', e, fun χ => congrArg Units.val (c χ)⟩
  · obtain ⟨h', e, c⟩ := hTF (S.torusGalois (arithmeticFrobenius k) h)
    refine ⟨h', ?_, fun χ => ?_⟩
    · exact (congrArg (fun y => S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift ϑF)
        (gF * y * gF⁻¹)) (S.smul_point _ h)).trans e
    · exact (S.characterValue_torusGalois _ _ h).symm.trans (congrArg Units.val (c χ))

/-- The unrestricted split model also suffices for the assembly, since it supplies
the model in every case covered by the good-characteristic hypothesis. -/
theorem geometricAssembly : GeometricAssemblyStatement.{i,x,y,r,u} :=
  geometricAssembly_of_good geometricAssemblyGood

end Langlands.Endoscopy.Weighted.Facet
