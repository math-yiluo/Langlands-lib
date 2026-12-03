import Langlands.BruhatTits.IntegralModels.ConcaveMultipliableRootBlockModel
import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent

/-! # Factor models at real concave depths

For a real function `g` on the character lattice, nonnegative on the relative roots and at
zero, the factor sets of `G(K)_{x,g}` are the image of the minimal congruent torus filtration
at `g(0)` (index `none`) and the root blocks `U_{a,x,g(a)} U_{2a,x,g(2a)}` (index `some a`).
They lie in `G(K)_{x,g}` and generate it. Over a torus/root model family of the depth-zero
model, each factor set is the image of the integral points of a smooth model with
geometrically connected fibres, whose `n`-th congruence subgroup maps onto the factor set at
`g + n` as soon as `g(2a) ≤ 2 g(a)` for every multipliable root `a`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- The factor sets at a real depth function `g`: the image of the minimal congruent torus
filtration at `g(0)` for the index `none`, and the block `U_{a,x,g(a)} U_{2a,x,g(2a)}` for the
index `some a`. -/
def concaveFactorSet (x : B.Apartment) (g : characterLattice B.S → ℝ) :
    Option (relativeRoots B.i) → Set (rationalPoints H)
  | none => (B.torusImageWith (B.minimalCongruentTorusFiltration hT) (g 0).toNNReal :
      Set (rationalPoints H))
  | some a => B.apartment.filtrationBlock x g a

variable (x : B.Apartment)

/-- At a nonnegative ordinary depth the torus filtration of `depthMoyPrasad` is the minimal
congruent one. -/
theorem depthTorusFiltration_ord_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    B.depthTorusFiltration hT (DepthIndex.ord r) =
      B.minimalCongruentTorusFiltration hT r.toNNReal := by
  have h := B.depthTorusFiltration_ord hT r.toNNReal
  rwa [Real.coe_toNNReal r hr] at h

/-- `G(K)_{x,g}` at ordinary depths `g` with `g(0) ≥ 0`, written with the minimal congruent
torus filtration and the root filtrations. -/
theorem depthMoyPrasad_ord_eq (g : characterLattice B.S → ℝ) (h0 : 0 ≤ g 0) :
    B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) =
      B.torusImageWith (B.minimalCongruentTorusFiltration hT) (g 0).toNNReal ⊔
        ⨆ a : relativeRoots B.i, B.apartment.filtration x a (g a) := by
  simp only [depthMoyPrasad, KPApartmentData.depthFiltration_ord,
    B.depthTorusFiltration_ord_of_nonneg hT h0]
  rfl

/-- `G(K)_{x,f}` only depends on the values of `f` at the relative roots and at zero. -/
theorem depthMoyPrasad_congr {f f' : characterLattice B.S → DepthIndex}
    (h : ∀ b ∈ relativeRoots B.i ∪ {0}, f b = f' b) :
    B.depthMoyPrasad hT x f = B.depthMoyPrasad hT x f' := by
  unfold depthMoyPrasad
  rw [h 0 (Or.inr rfl)]
  congr 1
  exact iSup_congr fun a => by rw [h a (Or.inl a.2)]

/-- The block at `a` only depends on the depths at `a` and, when `2a` is a root, at `2a`. -/
theorem filtrationBlock_congr {g g' : characterLattice B.S → ℝ} (a : relativeRoots B.i)
    (ha : g a = g' a)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i → g (2 • a) = g' (2 • a)) :
    B.apartment.filtrationBlock x g a = B.apartment.filtrationBlock x g' a := by
  unfold KPApartmentData.filtrationBlock
  rw [ha]
  by_cases h2a : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
  · rw [h2 h2a]
  · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2a,
      B.apartment.doubleFiltration_of_not_mem x a _ h2a]

/-- The root filtrations at depth `g` lie in `G(K)_{x,g}`. -/
theorem filtration_le_depthMoyPrasad (g : characterLattice B.S → ℝ) (a : relativeRoots B.i) :
    B.apartment.filtration x a (g a) ≤ B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) := by
  intro z hz
  apply (le_sup_right : _ ≤ B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)))
  apply le_iSup (fun a : relativeRoots B.i =>
    B.apartment.depthFiltration x a (DepthIndex.ord (g a))) a
  rw [KPApartmentData.depthFiltration_ord]
  exact hz

/-- The factor sets at depth `g` lie in `G(K)_{x,g}`. -/
theorem concaveFactorSet_subset (g : characterLattice B.S → ℝ) (h0 : 0 ≤ g 0)
    (o : Option (relativeRoots B.i)) :
    B.concaveFactorSet hT x g o ⊆
      (B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) : Set (rationalPoints H)) := by
  cases o with
  | none =>
    intro z hz
    rw [depthMoyPrasad_ord_eq B hT x g h0]
    exact (le_sup_left : B.torusImageWith (B.minimalCongruentTorusFiltration hT) (g 0).toNNReal ≤
      _) hz
  | some a =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine (B.depthMoyPrasad hT x _).mul_mem (B.filtration_le_depthMoyPrasad hT x g a hu) ?_
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a _ h2] at hv
      exact B.filtration_le_depthMoyPrasad hT x g ⟨_, h2⟩ hv
    · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2] at hv
      rw [SetLike.mem_coe, Subgroup.mem_bot] at hv
      rw [hv]
      exact one_mem _

/-- **Generation by the factor sets.** If subgroups `S o` have the factor sets at depth `g`
as underlying sets, they generate `G(K)_{x,g}`. -/
theorem depthMoyPrasad_eq_iSup_of_factorSets (g : characterLattice B.S → ℝ) (h0 : 0 ≤ g 0)
    (S : Option (relativeRoots B.i) → Subgroup (rationalPoints H))
    (hS : ∀ o, (S o : Set (rationalPoints H)) = B.concaveFactorSet hT x g o) :
    B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) = ⨆ o, S o := by
  apply le_antisymm
  · rw [depthMoyPrasad_ord_eq B hT x g h0]
    refine sup_le ?_ (iSup_le fun a => ?_)
    · intro z hz
      have hz' : z ∈ (S none : Set (rationalPoints H)) := by
        rw [hS none]
        exact hz
      exact le_iSup S none hz'
    · intro z hz
      have hz' : z ∈ (S (some a) : Set (rationalPoints H)) := by
        rw [hS (some a)]
        exact ⟨z, hz, 1, (B.apartment.doubleFiltration x a _).one_mem, mul_one z⟩
      exact le_iSup S (some a) hz'
  · refine iSup_le fun o z hz => ?_
    have hz' : z ∈ B.concaveFactorSet hT x g o := by
      rw [← hS o]
      exact hz
    exact B.concaveFactorSet_subset hT x g h0 o hz'

/-- The factor sets decrease when the depths increase at the relative roots and at zero. -/
theorem concaveFactorSet_antitone {g g' : characterLattice B.S → ℝ}
    (hle : ∀ b ∈ relativeRoots B.i ∪ {0}, g b ≤ g' b) (o : Option (relativeRoots B.i)) :
    B.concaveFactorSet hT x g' o ⊆ B.concaveFactorSet hT x g o := by
  cases o with
  | none =>
    exact Subgroup.map_mono (B.minimalCongruentTorusFiltration_antitone hT
      (Real.toNNReal_le_toNNReal (hle 0 (Or.inr rfl))))
  | some a =>
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨u, B.apartment.filtration_antitone x a (hle a (Or.inl a.2)) hu, v, ?_, rfl⟩
    by_cases h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a _ h2] at hv ⊢
      exact B.apartment.filtration_antitone x _ (hle _ (Or.inl h2)) hv
    · rw [B.apartment.doubleFiltration_of_not_mem x a _ h2] at hv ⊢
      exact hv

/-- `G(K)_{x,g}` decreases when the depths increase at the relative roots and at zero. -/
theorem depthMoyPrasad_antitone {g g' : characterLattice B.S → ℝ} (h0 : 0 ≤ g 0)
    (hle : ∀ b ∈ relativeRoots B.i ∪ {0}, g b ≤ g' b) :
    B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g' b)) ≤
      B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) := by
  rw [depthMoyPrasad_ord_eq B hT x g h0,
    depthMoyPrasad_ord_eq B hT x g' (h0.trans (hle 0 (Or.inr rfl)))]
  exact sup_le_sup (Subgroup.map_mono (B.minimalCongruentTorusFiltration_antitone hT
      (Real.toNNReal_le_toNNReal (hle 0 (Or.inr rfl)))))
    (iSup_mono fun a => B.apartment.filtration_antitone x a (hle a (Or.inl a.2)))

/-- At depths vanishing at the relative roots and at zero, the factor sets are the depth-zero
factor sets. -/
theorem concaveFactorSet_eq_zero {g : characterLattice B.S → ℝ}
    (hg : ∀ b ∈ relativeRoots B.i ∪ {0}, g b = 0) (o : Option (relativeRoots B.i)) :
    B.concaveFactorSet hT x g o = B.minimalCongruentFactorSet hT x 0 o := by
  cases o with
  | none =>
    change ((B.torusImageWith (B.minimalCongruentTorusFiltration hT) (g 0).toNNReal :
      Subgroup (rationalPoints H)) : Set (rationalPoints H)) = _
    rw [hg 0 (Or.inr rfl), Real.toNNReal_zero]
    rfl
  | some a =>
    change B.apartment.filtrationBlock x g a =
      B.apartment.filtrationBlock x (fun _ => ((0 : ℝ≥0) : ℝ)) a
    exact B.filtrationBlock_congr x a (by rw [hg a (Or.inl a.2)]; rfl)
      (fun h2 => by rw [hg _ (Or.inl h2)]; rfl)

/-- At depths vanishing at the relative roots and at zero, `G(K)_{x,g}` is `G(K)ᵐᶜ_{x,0}`. -/
theorem depthMoyPrasad_eq_zero {g : characterLattice B.S → ℝ}
    (hg : ∀ b ∈ relativeRoots B.i ∪ {0}, g b = 0) :
    B.depthMoyPrasad hT x (fun b => DepthIndex.ord (g b)) = B.minimalCongruentMoyPrasad hT x 0 := by
  rw [← B.depthMoyPrasad_ord hT x 0]
  apply B.depthMoyPrasad_congr hT x
  intro b hb
  rw [hg b hb, NNReal.coe_zero]

end MaximalUnramified.BuildingData

namespace ValuedUnitaryRootGroupCoordinates

open SU3Root BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (P : ValuedUnitaryRootGroupCoordinates B a)

set_option maxRecDepth 4000 in
/-- **Two-depth block models over a valuation ring equal to that of `K`.** For every
representative `q : U → G` of the root subgroup of the multipliable root `a` and real depths
`r`, `s` with `s ≤ 2r`, the two-depth block model, retargeted to `U`, is a smooth model with
geometrically connected fibres whose integral points map onto `U_{a,y,r} U_{2a,y,s}` and whose
`n`-th congruence subgroup maps onto `U_{a,y,r+n} U_{2a,y,s+n}`. -/
theorem exists_twoDepthBlockModel (hP : P.IsDoubleRootCentral)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i)
    {O : ValuationSubring (inertiaFixedField F)}
    (hO : (MaximalUnramified.valuation F).valuationSubring = O) (y : B.Apartment)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ G) (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q) {r s : ℝ}
    (hrs : s ≤ 2 * r) :
    ∃ M : IntegralModel O (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
          Set (rationalPoints G)) =
        (B.apartment.filtration y a r : Set (rationalPoints G)) *
          (B.apartment.filtration y (2 • (a : characterLattice B.S)) s :
            Set (rationalPoints G)) ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints G)) =
        (B.apartment.filtration y a (r + (n : ℕ)) : Set (rationalPoints G)) *
          (B.apartment.filtration y (2 • (a : characterLattice B.S)) (s + (n : ℕ)) :
            Set (rationalPoints G)) := by
  subst hO
  let e : U ≅ P.weilGroup := hq.isoOfIsRepresentedBy P.isRootSubgroup
  have he : e.hom ≫ P.inclusion = q :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hq P.isRootSubgroup
  have hsm : (P.twoDepthBlockModel y r s).IsSmooth :=
    P.normalizedValuation_isRamified.canonicalWeilLatticeModel_isSmooth
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
      P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
      (2 * P.latticeDepth y (s / 2))
  have hcon : (P.twoDepthBlockModel y r s).HasGeometricallyConnectedFibres :=
    P.normalizedValuation_isRamified.canonicalWeilLatticeModel_hasGeometricallyConnectedFibres
      (MaximalUnramified.valuation F).valuationSubring (inertiaFixedField F) P.integers P.base
      P.extension P.normalizedValuation_isValuationIntegers (P.latticeDepth y r)
      (2 * P.latticeDepth y (s / 2))
  refine ⟨(P.twoDepthBlockModel y r s).retarget e.symm, hsm, hcon, ?_, fun n => ?_⟩
  · rw [IntegralModel.retarget_integralPoints, rationalPoints_map_map_inv e he]
    exact P.twoDepthBlockModel_integralPoints_map hP h2 y r s
  · rw [IntegralModel.retarget_congruenceSubgroupAt, rationalPoints_map_map_inv e he,
      P.twoDepthBlockModel_congruenceSubgroupAt y hrs n]
    exact P.twoDepthBlockModel_integralPoints_map hP h2 y _ _

end ValuedUnitaryRootGroupCoordinates

end Langlands.Geometry.Building

namespace Langlands.BruhatTits.IntegralModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- **Root block models at real concave depths.** For a relative root `a`, a representative
`q : U → H` of its root subgroup and a real function `g` with `g(2a) ≤ 2 g(a)` when `2a` is a
root, there is a smooth model of `U` with geometrically connected fibres whose integral points
map onto the block `U_{a,x,g(a)} U_{2a,x,g(2a)}` and whose `n`-th congruence subgroup maps onto
the block at `g + n`. -/
theorem exists_concaveRootBlockModel (B : MaximalUnramified.BuildingData F H) (x : B.Apartment)
    (a : relativeRoots B.i)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ H) (hq : (RelativeRoot.subgroup B.i a).IsRepresentedBy q)
    (g : characterLattice B.S → ℝ)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      g (2 • (a : characterLattice B.S)) ≤ 2 * g a) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints H)) :
          Set (rationalPoints H)) = B.apartment.filtrationBlock x g a ∧
      ∀ n : ℕ+, ((M.congruenceSubgroupAt n).map (rationalPoints.map q) :
          Set (rationalPoints H)) =
        B.apartment.filtrationBlock x (fun b => g b + ((n : ℕ) : ℝ)) a := by
  by_cases h2a : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i
  · obtain ⟨P, hP⟩ := exists_valuedUnitaryRootGroupCoordinates_double B a h2a
    obtain ⟨M, hM, hMc, hpts, hcong⟩ := P.exists_twoDepthBlockModel hP h2a
      (MaximalUnramified.valuationSubring_eq F) x q hq (h2 h2a)
    refine ⟨M, hM, hMc, ?_, fun n => ?_⟩
    · rw [hpts, KPApartmentData.filtrationBlock, B.apartment.doubleFiltration_of_mem x a _ h2a]
    · rw [hcong n, KPApartmentData.filtrationBlock,
        B.apartment.doubleFiltration_of_mem x a _ h2a]
  · have : Smooth H.X.hom := B.isConnectedReductive.smooth
    have h2' : (2 : ℤ) • (a : characterLattice B.S) ∉ relativeRoots B.i := by
      rwa [two_zsmul, ← two_nsmul]
    have hhigh : RelativeRoot.HasNoHigherRoots B.i a :=
      B.hasOppositeFactorPairs.hasNoHigherRoots_of_two_not_mem B.i
        B.isMaximalSplitTorus.1.1 h2'
    have hblock : ∀ f : characterLattice B.S → ℝ, B.apartment.filtrationBlock x f a =
        (B.apartment.filtration x a (f a) : Set (rationalPoints H)) := by
      intro f
      rw [KPApartmentData.filtrationBlock,
        B.apartment.doubleFiltration_of_not_mem x a _ h2a, Subgroup.coe_bot, Set.mul_singleton]
      simp
    obtain ⟨M, hM, hMc, hpts, hcong⟩ :=
      exists_unramifiedRootModel_congruence_of_noHigherRoots B x a hhigh q hq (g a)
    refine ⟨M, hM, hMc, by rw [hpts, hblock], fun n => ?_⟩
    rw [hcong n, hblock]

variable {B : MaximalUnramified.BuildingData F H} (hT : IsTorus B.centralizer.Z)
  {E : UnramifiedZeroDatum F H} (hrep : (torusCentralizer B.i).IsRepresentedBy E.i)
  {x : B.Apartment} {N₀ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) H}
  (A : TorusRootModelFamilyData B E x {x} N₀)

include hrep in
/-- **The factor models at real concave depths.** For each index of the family and a real
function `g` with `g(0) ≥ 0` and `g(2a) ≤ 2 g(a)` for every multipliable root `a`, there is a
smooth model of the factor group with geometrically connected fibres whose integral points
and congruence subgroups map onto the factor sets at depths `g` and `g + n`. -/
theorem TorusRootModelFamilyData.exists_concaveFactorModel (o : Option (relativeRoots B.i))
    (g : characterLattice B.S → ℝ) (h0 : 0 ≤ g 0)
    (h2 : ∀ a : relativeRoots B.i, 2 • (a : characterLattice B.S) ∈ relativeRoots B.i →
      g (2 • (a : characterLattice B.S)) ≤ 2 * g a) :
    ∃ N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) (A.genericGroup o),
      N.IsSmooth ∧ N.HasGeometricallyConnectedFibres ∧
      ((N.integralPoints.map (rationalPoints.map (A.genericMap o)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.concaveFactorSet hT x g o ∧
      ∀ n : ℕ+, (((N.congruenceSubgroupAt n).map (rationalPoints.map (A.genericMap o)) :
          Subgroup (rationalPoints H)) : Set (rationalPoints H)) =
        B.concaveFactorSet hT x (fun b => g b + ((n : ℕ) : ℝ)) o := by
  cases o with
  | none =>
    obtain ⟨M, hM, hMc, hpts, hcong⟩ :=
      exists_minimalCongruentTorusFactorModel B hT E hrep (g 0).toNNReal
    refine ⟨M, hM, hMc, congrArg (fun S : Subgroup (rationalPoints H) =>
      (S : Set (rationalPoints H))) hpts, fun n => ?_⟩
    have hn : (g 0 + ((n : ℕ) : ℝ)).toNNReal = (g 0).toNNReal + ((n : ℕ) : ℝ≥0) := by
      rw [Real.toNNReal_add h0 (Nat.cast_nonneg _), Real.toNNReal_natCast]
    change _ = ((B.torusImageWith (B.minimalCongruentTorusFiltration hT)
      (g 0 + ((n : ℕ) : ℝ)).toNNReal : Subgroup (rationalPoints H)) : Set (rationalPoints H))
    rw [hn]
    exact congrArg (fun S : Subgroup (rationalPoints H) => (S : Set (rationalPoints H)))
      (hcong n)
  | some a =>
    have : IsAffineHom (A.rootModel a).rootGroup.X.hom :=
      (A.rootModel a).isAffineHom_rootGroup
    exact exists_concaveRootBlockModel B x a (A.rootModel a).inclusion
      (A.rootModel a).isRootSubgroup g (h2 a)

end Langlands.BruhatTits.IntegralModels
