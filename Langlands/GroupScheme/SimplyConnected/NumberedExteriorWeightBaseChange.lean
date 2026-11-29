import Langlands.GroupScheme.SimplyConnected.NumberedExteriorWeights
import Langlands.GroupScheme.GaloisCocycleRefinement
import Langlands.GroupScheme.LocalGroupIsoRefinement
import Langlands.GroupScheme.Rational.HighestWeightBaseChange
import Langlands.GroupScheme.Rational.PositiveRootMonoidPointed
import Langlands.GroupScheme.Reductive.AdjointWeightBasis
import Langlands.GroupScheme.Reductive.TitsAlgebraTransport
import Langlands.GroupScheme.MatrixRepresentation.Reindex

/-! # Exterior weights in the refined special-linear chart -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SpecialLinearTitsCocycle

open MatrixRepresentation StarActionFiniteStage Chevalley

section TowerPoints

variable {B SL SM : Scheme.{u}} (bL : SL ⟶ B) (j : SM ⟶ SL) (bM : SM ⟶ B)
  (hc : j ≫ bL = bM)

private def towerTestHomOf (T : Over SM) :
    (Over.map bL).obj ((Over.map j).obj T) ⟶ (Over.map bM).obj T :=
  Over.homMk (𝟙 T.left) (by
    change (𝟙 T.left ≫ T.hom ≫ bM) = (T.hom ≫ j) ≫ bL
    rw [Category.id_comp, Category.assoc, hc])

private theorem baseChangePointsEquiv_groupTowerIsoOf (G : GroupScheme B)
    (T : Over SM) (x : T ⟶ ((GroupScheme.baseChange bM).obj G).X) :
    baseChangePointsEquiv bL G ((Over.map j).obj T)
      (baseChangePointsEquiv j ((GroupScheme.baseChange bL).obj G) T
        (x ≫ (groupTowerIsoOf bL j bM hc G).hom.hom.hom)) =
      towerTestHomOf bL j bM hc T ≫ baseChangePointsEquiv bM G T x := by
  subst bM
  have hT : towerTestHomOf bL j (j ≫ bL) rfl T = (Over.mapComp j bL).inv.app T := by
    apply Over.OverMorphism.ext
    rfl
  rw [baseChangePointsEquiv_base_comp, hT]
  simp only [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans, Category.assoc,
    ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

end TowerPoints

section Refine

variable {K L M : Type u} [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  {G : GroupScheme (Spec (CommRingCat.of K))} {n : ℕ}
  (E : LocalGroupIso (SpecialLinear.groupScheme (Fin (n + 1)) (CommRingCat.of K)) G
    (cover K L))

local notation "bL" => algebraBaseMap K L
local notation "bM" => algebraBaseMap K M
local notation "j" => algebraBaseMap L M
local notation "r" => GaloisCocycle.coverMap K L M

/-- Refining the special-linear chart gives the scalar extension of its
exterior representation under the actual group tower isomorphism. -/
theorem exteriorOnChart_refine (hc : j ≫ bL = bM) (a : ℕ) :
    exteriorOnChart (E.refine r) a =
      ((exteriorOnChart E a).baseChange j).restrict (groupTowerIsoOf bL j bM hc G).hom := by
  apply ext_pointMatrix
  intro T x
  rw [exteriorOnChart_pointMatrix, pointMatrix_restrict, pointMatrix_baseChange,
    exteriorOnChart_pointMatrix]
  let TL := (Over.map j).obj T
  let k := towerTestHomOf bL j bM hc T
  let aL := LocalGroupIso.baseChangeTestPoint (U := cover K L) TL
  let aM := LocalGroupIso.baseChangeTestPoint (U := cover K M) T
  let yM := baseChangePointsEquiv bM G T x
  let yL := baseChangePointsEquiv j ((GroupScheme.baseChange bL).obj G) T
    (x ≫ (groupTowerIsoOf bL j bM hc G).hom.hom.hom)
  have ha : aL = k ≫ (aM ≫ r) := by
    apply Over.OverMorphism.ext
    change TL.hom = 𝟙 T.left ≫ (T.hom ≫ j)
    exact (Category.id_comp _).symm
  have hy : baseChangePointsEquiv bL G TL yL = k ≫ yM :=
    baseChangePointsEquiv_groupTowerIsoOf bL j bM hc G T x
  apply congrArg (fun g : SpecialLinearGroup (Fin (n + 1)) Γ(T.left, ⊤) =>
    exteriorGL (n + 1) a Γ(T.left, ⊤) (SpecialLinearGroup.toGL g))
  change chartMatrix E (aM ≫ r) yM = chartMatrix E aL (baseChangePointsEquiv bL G TL yL)
  rw [ha, hy]
  change SpecialLinear.pointsEquiv _ (CommRingCat.of K) _ (E.symm.toFun (aM ≫ r) yM) =
    SpecialLinear.pointsEquiv _ (CommRingCat.of K) _ (E.symm.toFun (k ≫ (aM ≫ r)) (k ≫ yM))
  rw [E.symm.naturality, SpecialLinear.pointsEquiv_naturality]
  change _ = SpecialLinearGroup.map (Scheme.Hom.appTop (𝟙 T.left)).hom _
  rw [Scheme.Hom.id_appTop]
  apply Subtype.ext
  ext i l
  rfl

end Refine

local instance exteriorWeightBaseChangeAffine (K L : Type u) [Field K] [Field L] [Algebra K L]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap K L)).obj G).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap K L)))

section ReindexWeights

variable {k M : Type u} [Field k] [Field M] [Algebra k M]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem finrank_weightSpace_reindex (q : SplitPinning H)
    (ρ : MatrixRepresentation H I) (e : I ≃ J) (χ : characterLattice q.torus) :
    Module.finrank k (q.representationWeightSpace (ρ.reindex e) χ) =
      Module.finrank k (q.representationWeightSpace ρ χ) := by
  let E := MatrixRepresentation.reindexVector (k := k) e
  have h (v : I → k) : E v ∈ q.representationWeightSpace (ρ.reindex e) χ ↔
      v ∈ q.representationWeightSpace ρ χ := by
    rw [q.mem_representationWeightSpace_iff_affine, q.mem_representationWeightSpace_iff_affine]
    refine forall_congr' fun R => forall_congr' fun t => ?_
    rw [MatrixRepresentation.reindex_affineMatrix, MatrixRepresentation.reindexGL_val]
    let A : Matrix I I R := ρ.affineMatrix R (t ≫ q.inclusion.hom.hom)
    let w : I → R := fun i => algebraMap k R (v i)
    let c : R := Lie.characterValue χ t
    change (A.submatrix e.symm e.symm) *ᵥ (w ∘ e.symm) = (c • w) ∘ e.symm ↔ A *ᵥ w = c • w
    rw [Matrix.submatrix_mulVec_equiv]
    have hw : (w ∘ e.symm) ∘ e.symm.symm = w :=
      funext fun i => congrArg w (e.symm_apply_apply i)
    rw [hw]
    exact ⟨fun h => e.symm.surjective.injective_comp_right h, fun h => congrArg (· ∘ e.symm) h⟩
  have heq : q.representationWeightSpace (ρ.reindex e) χ =
      (q.representationWeightSpace ρ χ).map E.toLinearMap := by
    ext w
    obtain ⟨v, rfl⟩ := E.surjective w
    rw [h]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨v', hv', he⟩ => E.injective he ▸ hv'⟩
  rw [heq, E.finrank_map_eq]

omit [Fintype J] [DecidableEq J] in
private theorem finrank_weightSpace_baseChangeField_fintype (q : SplitPinning H)
    (ρ : MatrixRepresentation H I) (χ : characterLattice q.torus) :
    Module.finrank M ((q.baseChangeField (K := M)).representationWeightSpace
      (ρ.baseChange (algebraBaseMap k M)) (characterLattice.baseChange (algebraBaseMap k M) _ χ)) =
      Module.finrank k (q.representationWeightSpace ρ χ) := by
  let e := Fintype.equivFin I
  let b := algebraBaseMap k M
  have hρ : (ρ.reindex e).baseChange b = (ρ.baseChange b).reindex e := by
    apply ext_pointMatrix
    intro T x
    rw [pointMatrix_baseChange, reindex_pointMatrix, reindex_pointMatrix, pointMatrix_baseChange]
    rfl
  rw [← finrank_weightSpace_reindex _ _ e, ← hρ,
    SplitPinning.finrank_representationWeightSpace_baseChangeField, finrank_weightSpace_reindex]

end ReindexWeights

section Absolute

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d : TitsIndexData G} {n : ℕ} {e : d.Vertex ≃ Fin n}
  (p : Presentation d e)

local instance : Algebra p.L (SeparableClosure K) := p.embedding.toRingHom.toAlgebra

local instance : IsScalarTower K p.L (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro x
    exact (p.embedding.commutes x).symm)

local notation "bL" => algebraBaseMap K p.L
local notation "bM" => algebraBaseMap K (SeparableClosure K)
local notation "j" => algebraBaseMap p.L (SeparableClosure K)
local notation "q" => p.stage.toSplitPinning
local notation "Q" => d.pinning.toSplitPinning

/-- The finite chart refined to the separable closure, acting on the stated exterior degree. -/
def Presentation.absoluteExterior (a : ℕ) :
    MatrixRepresentation ((GroupScheme.baseChange bM).obj G) (Set.powersetCard (Fin (n + 1)) a) :=
  exteriorOnChart (p.localIso.refine (GaloisCocycle.coverMap K p.L (SeparableClosure K))) a

private def refinedTorusIso : (Q).torus ≅ ((q).baseChangeField (K := SeparableClosure K)).torus :=
  towerIsoOf bL j d.pinning.torus bM p.tower_commutes ≪≫
    (CommGroupScheme.baseChange j).mapIso ((CommGroupScheme.baseChange bL).mapIso p.torusIso.symm)

private theorem refinedTorusIso_square :
    (Q).inclusion ≫ (groupTowerIsoOf bL j bM p.tower_commutes G).hom =
    CommGroupScheme.groupHom (refinedTorusIso p).hom ≫
      ((q).baseChangeField (K := SeparableClosure K)).inclusion := by
  have hi : d.pinning.inclusion = CommGroupScheme.groupHom p.torusIso.inv ≫ p.stage.inclusion := by
    rw [← p.inclusion_eq, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (p.torusIso.inv ≫ p.torusIso.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  refine (towerIsoOf_square bL j d.pinning.torus bM p.tower_commutes d.pinning.inclusion).trans ?_
  rw [hi, Functor.map_comp, Functor.map_comp, ← Category.assoc]
  rfl

private theorem refinedTorusIso_weight (χ : characterLattice (q).torus) :
    p.rootEquiv.weightMap χ = (characterLattice.congr (refinedTorusIso p)).symm
      (characterLattice.baseChange j (q).torus χ) := by
  refine (p.weight_eq χ).trans ?_
  change (towerIsoOf bL j d.pinning.torus bM p.tower_commutes).hom ≫
      ((CommGroupScheme.baseChange j).map (((CommGroupScheme.baseChange bL).map p.torusIso.inv) ≫ χ) ≫
        (Gm.commBaseChangeIso j).hom) =
    ((towerIsoOf bL j d.pinning.torus bM p.tower_commutes).hom ≫
      (CommGroupScheme.baseChange j).map ((CommGroupScheme.baseChange bL).map p.torusIso.inv)) ≫
        ((CommGroupScheme.baseChange j).map χ ≫ (Gm.commBaseChangeIso j).hom)
  simp only [Functor.map_comp, Category.assoc]

/-- Each weight space of the refined exterior representation has the dimension of its
finite-chart weight space. The comparison uses the same numbering and character map. -/
theorem Presentation.finrank_absoluteExterior_weightSpace (a : ℕ)
    (χ : characterLattice (q).torus) :
    Module.finrank (SeparableClosure K)
      ((Q).representationWeightSpace (p.absoluteExterior a) (p.rootEquiv.weightMap χ)) =
    Module.finrank p.L ((q).representationWeightSpace (exteriorOnChart p.localIso a) χ) := by
  rw [Presentation.absoluteExterior, exteriorOnChart_refine p.localIso p.tower_commutes,
    refinedTorusIso_weight p, SplitPinning.representationWeightSpace_restrict_iso
      (groupTowerIsoOf bL j bM p.tower_commutes G) (refinedTorusIso p) (refinedTorusIso_square p)]
  exact finrank_weightSpace_baseChangeField_fintype _ _ _

private theorem weightMap_mem_positiveRootMonoid {χ : characterLattice (q).torus}
    (hχ : χ ∈ (q).positiveRootMonoid) : p.rootEquiv.weightMap χ ∈ (Q).positiveRootMonoid := by
  let F := p.rootEquiv.weightEquiv.toLinearMap.toAddMonoidHom
  have hmap : (q).positiveRootMonoid.map F ≤ (Q).positiveRootMonoid := by
    rw [SplitPinning.positiveRootMonoid, AddMonoidHom.map_mclosure, AddSubmonoid.closure_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have h := (Q).simpleRoot_mem_positiveRootMonoid
      ⟨p.rootEquiv.indexEquiv a.val, (p.base_iff a.val).mp a.prop⟩
    exact (RootPairing.Hom.root_weightMap_apply _ _ a.val p.rootEquiv.toHom).symm ▸ h
  exact hmap ⟨χ, hχ, rfl⟩

/-- The numbered fundamental character has multiplicity one in the refined exterior
representation and is maximal among its occurring weights. -/
theorem Presentation.absoluteExterior_fundamentalWeight (hsc : IsSimplyConnected G) (a : Fin n) :
    let lam : characterLattice (Q).torus := d.absoluteFundamentalCharacter hsc (e.symm a)
    let ρ := p.absoluteExterior (a.val + 1)
    Module.finrank (SeparableClosure K) ((Q).representationWeightSpace ρ lam) = 1 ∧
      ∀ mu, (Q).representationWeightSpace ρ mu ≠ ⊥ →
        mu - lam ∈ (Q).positiveRootMonoid → mu = lam := by
  have h := p.exteriorOnChart_fundamentalWeight hsc a
  dsimp only at h ⊢
  have hw : p.rootEquiv.weightEquiv (p.stageFundamentalCharacter hsc a) =
      (d.absoluteFundamentalCharacter hsc (e.symm a) : characterLattice (Q).torus) :=
    p.stageFundamentalCharacter_weightMap hsc a
  rw [← hw]
  constructor
  · exact (p.finrank_absoluteExterior_weightSpace (a.val + 1) _).trans h.1
  · intro mu hmu hpos
    obtain ⟨ν, rfl⟩ := p.rootEquiv.weightEquiv.surjective mu
    have hν : (q).representationWeightSpace (exteriorOnChart p.localIso (a.val + 1)) ν ≠ ⊥ := by
      intro hbot
      apply hmu
      apply Submodule.finrank_eq_zero.mp
      have hd := p.finrank_absoluteExterior_weightSpace (a.val + 1) ν
      rw [hbot, finrank_bot] at hd
      exact hd
    have hn := weightMap_mem_positiveRootMonoid p (h.2 ν hν)
    rw [show p.rootEquiv.weightMap (p.stageFundamentalCharacter hsc a - ν) =
      p.rootEquiv.weightEquiv (p.stageFundamentalCharacter hsc a) - p.rootEquiv.weightEquiv ν from
        p.rootEquiv.weightEquiv.map_sub _ _] at hn
    exact sub_eq_zero.mp ((Q).eq_zero_of_mem_positiveRootMonoid_of_neg_mem hpos
      (by simpa only [neg_sub] using hn))

end Absolute

end Langlands.GroupScheme.SpecialLinearTitsCocycle
