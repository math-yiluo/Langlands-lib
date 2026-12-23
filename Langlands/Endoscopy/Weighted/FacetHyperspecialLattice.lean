import Langlands.Endoscopy.Weighted.FacetHyperspecial
import Langlands.Endoscopy.Weighted.GeometricToralIntegral
import Langlands.Endoscopy.Weighted.GeometricLatticeBaseChange
import Langlands.GroupScheme.IntegralModel.SplitTorusWeightProjection

/-! # Toral coordinates of the geometric lattice in a test chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u g
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The finite set of all simple indices, as in the chart definitions. -/
local instance univFintype : Fintype (Set.univ : Set D.I) := Fintype.ofFinite _

/-- A toral vector of a test chart in the geometric lattice has integral coordinates. -/
theorem TestPinning.toral_nonneg_of_mem {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w) (X : ToralPoint D K)
    (hX : e.chart.expand (X, 0) ∈ C.geometricLattice) (χ : D.X) : 0 ≤ ν (X χ) := by
  obtain ⟨ξ, hξ, hE⟩ := e.chart.toral X
  have h := ToralIntegral.geometric_toral_integral C.B a.p.toSplitPinning.torus
    a.p.toSplitPinning.inclusion a.p.toSplitPinning.isSplitTorus
    a.p.toSplitPinning.isMaximalTorus.2.1 (Y := e.chart.expand (X, 0)) hX ξ e.chart.g hE
    (e.chart.L.weight χ)
  rw [← hξ, LeviCoordinates.coordinates_apply] at h
  exact h

/-- In an internal direct sum, the vector `v₀ + ∑ a ∈ s, c a`, where `v₀` lies in the summand
`i₀` and each `c a` in the summand `χ a` for an injective `χ` avoiding `i₀`, projects to `v₀`
on the summand `i₀` and to `c b` on the summand `χ b` for `b ∈ s`. -/
theorem projection_add_sum {R M W J : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq W] {N : W → Submodule R M} (h : DirectSum.IsInternal N) {i₀ : W}
    {v₀ : M} (h₀ : v₀ ∈ N i₀) {χ : J → W} (hχ : Function.Injective χ) (hne : ∀ a, χ a ≠ i₀)
    {c : J → M} (hc : ∀ a, c a ∈ N (χ a)) (s : Finset J) :
    InternalSum.projection h i₀ (v₀ + ∑ a ∈ s, c a) = v₀ ∧
      ∀ b ∈ s, InternalSum.projection h (χ b) (v₀ + ∑ a ∈ s, c a) = c b := by
  constructor
  · rw [map_add, map_sum, InternalSum.projection_of_mem h h₀,
      Finset.sum_eq_zero fun a _ => InternalSum.projection_of_mem_ne h (hne a) (hc a), add_zero]
  · intro b hb
    rw [map_add, map_sum, InternalSum.projection_of_mem_ne h (fun h' => hne b h'.symm) h₀,
      zero_add, Finset.sum_eq_single b (fun a _ hab => InternalSum.projection_of_mem_ne h
        (fun h' => hab (hχ h')) (hc a)) (fun hb' => absurd hb hb'),
      InternalSum.projection_of_mem h (hc b)]

open Classical in
/-- **Root-line splitting of the geometric lattice.** Let `O` be a domain with fraction field
`K` whose image in `K` consists of the elements of nonnegative valuation, and let `i` be a split
torus of the base change of `C.B` to `O` whose generic fibre is the split maximal torus of the
pinning `a.p`. For `x` in the geometric lattice with chart coordinates `(X, z)`, the toral part
`e.chart.expand (X, 0)` and every root component `z b • e.chart.root b` lie in the geometric
lattice. -/
theorem TestPinning.split_mem {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (O : Type u) [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [Algebra ↥𝒪[F] O] [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] O K] [IsScalarTower ↥𝒪[F] F K]
    (hO : ∀ z : K, 0 ≤ ν z ↔ ∃ o : O, algebraMap O K o = z) {I : Type u} [Fintype I]
    (i : splitTorus (Spec (CommRingCat.of O)) I ⟶ (C.B.baseChange O K).group)
    (φ : splitTorus (Spec (CommRingCat.of K)) I ≅ a.p.toSplitPinning.torus.toGrp)
    (hi : (C.B.baseChange O K).genericSplitTorusHom i = φ.hom ≫ a.p.toSplitPinning.inclusion)
    {x : Additive (lieKernel C.G K)} (hx : x ∈ C.geometricLattice) :
    e.chart.expand ((e.chart.expand.symm x).1, 0) ∈ C.geometricLattice ∧
      ∀ b, (e.chart.expand.symm x).2 b • e.chart.root b ∈ C.geometricLattice := by
  have : Smooth (C.B.baseChange O K).group.X.hom := C.B.isSmooth_baseChange O K C.smooth
  let kbc := Lie.kernelBaseChangeLinearEquiv F K C.G K
  have hproj (χ : characterLattice a.p.toSplitPinning.torus) :
      kbc (InternalSum.projection (isInternal_weightSpace_of_isSplitTorus K _
        a.p.toSplitPinning.torus a.p.toSplitPinning.isSplitTorus a.p.toSplitPinning.inclusion)
          χ (kbc.symm x)) ∈ C.geometricLattice := by
    have h1 := (LocalModel.mem_geometricLattice_iff_baseChange C.B O C.smooth hO x).1 hx
    have h2 := IntegralModel.projection_weightSpace_mem_lieLattice (C.B.baseChange O K) i
      a.p.toSplitPinning.isSplitTorus a.p.toSplitPinning.inclusion φ.symm hi χ h1
    have h3 : GenericLie.equiv O _ (LocalModel.extendedLie O x) = kbc.symm x :=
      LinearEquiv.apply_symm_apply _ _
    rw [h3] at h2
    refine (LocalModel.mem_geometricLattice_iff_baseChange C.B O C.smooth hO _).2 ?_
    change (GenericLie.equiv O _).symm (kbc.symm (kbc _)) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact h2
  -- from here on everything is phrased through the chart's own group `e.chart.G`
  let kbc' := Lie.kernelBaseChangeLinearEquiv F K e.chart.G K
  have hInt := isInternal_weightSpace_of_isSplitTorus K _ e.chart.p.toSplitPinning.torus
    e.chart.p.toSplitPinning.isSplitTorus e.chart.p.toSplitPinning.inclusion
  have hproj' (χ : characterLattice e.chart.p.toSplitPinning.torus) :
      kbc' (InternalSum.projection hInt χ (kbc'.symm x)) ∈ C.geometricLattice :=
    hproj χ
  have hg (v : Additive (lieKernel e.chart.G K)) : adjoint e.chart.G K e.chart.g v = v := by
    change adjoint C.G K 1 v = v
    rw [map_one]
    rfl
  set X := (e.chart.expand.symm x).1 with hXdef
  set z := (e.chart.expand.symm x).2 with hzdef
  obtain ⟨ξ, -, hE⟩ := e.chart.toral X
  have hE' : e.chart.expand (X, 0) = kbc' (toralVector e.chart.p.toSplitPinning ξ) :=
    hE.trans (hg _)
  have hroot (b : (Set.univ : Set D.I)) : e.chart.root b = kbc' (e.chart.raw b) := hg _
  have hR : e.chart.expand (0, z) = kbc' (∑ b, z b • e.chart.raw b) := by
    rw [e.chart.roots, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hg, map_smul]
  have hxz : e.chart.expand (X, z) = x := e.chart.expand.apply_symm_apply x
  have hsplit0 : kbc'.symm (e.chart.expand (X, z)) =
      toralVector e.chart.p.toSplitPinning ξ + ∑ b, z b • e.chart.raw b := by
    have hpair : (X, z) = (X, 0) + (0, z) := by
      simp
    rw [hpair, map_add, hE', hR, ← map_add, LinearEquiv.symm_apply_apply]
  have hsplit : kbc'.symm x = toralVector e.chart.p.toSplitPinning ξ + ∑ b, z b • e.chart.raw b :=
    (congrArg kbc'.symm hxz).symm.trans hsplit0
  have hdec := projection_add_sum hInt (v₀ := toralVector e.chart.p.toSplitPinning ξ)
    (Lie.targetMap_mem_weightSpace_zero e.chart.p.toSplitPinning.inclusion ξ)
    (χ := fun b : (Set.univ : Set D.I) => e.chart.L.weight (D.datum.root b))
    (e.chart.L.weight.injective.comp (D.datum.root.injective.comp Subtype.val_injective))
    (fun b => (LinearEquiv.map_ne_zero_iff e.chart.L.weight).2 (D.datum.ne_zero _))
    (c := fun b => z b • e.chart.raw b)
    (fun b => Submodule.smul_mem _ _ (e.chart.mem b)) Finset.univ
  rw [← hsplit] at hdec
  refine ⟨?_, fun b => ?_⟩
  · have h := hproj' 0
    rw [hdec.1] at h
    rw [hE']
    exact h
  · have h := hproj' (e.chart.L.weight (D.datum.root b))
    rw [hdec.2 b (Finset.mem_univ b), map_smul] at h
    rw [hroot]
    exact h

/-- **Coordinate description of the geometric lattice from its parts.** If the toral vectors
of a test chart in the geometric lattice are those with integral coordinates, the multiples of
each chart root vector in it are those with integral coefficient, and the lattice splits along
the chart decomposition, then the lattice consists exactly of the vectors with integral chart
coordinates. -/
theorem TestPinning.mem_iff_of_parts {C : LocalLevi π ρ S} (a : TestPinning C)
    {w : Words (Set.univ : Set D.I)} (e : (a.data P).Expansion w)
    (hT : ∀ X : ToralPoint D K,
      e.chart.expand (X, 0) ∈ C.geometricLattice ↔ ∀ χ, 0 ≤ ν (X χ))
    (hR : ∀ (b : (Set.univ : Set D.I)) (z : K),
      z • e.chart.root b ∈ C.geometricLattice ↔ 0 ≤ ν z)
    (hS : ∀ x ∈ C.geometricLattice,
      e.chart.expand ((e.chart.expand.symm x).1, 0) ∈ C.geometricLattice ∧
        ∀ b, (e.chart.expand.symm x).2 b • e.chart.root b ∈ C.geometricLattice)
    (x : Additive (lieKernel C.G K)) :
    x ∈ C.geometricLattice ↔
      (∀ χ, 0 ≤ ν ((e.chart.expand.symm x).1 χ)) ∧ ∀ b, 0 ≤ ν ((e.chart.expand.symm x).2 b) := by
  constructor
  · intro hx
    exact ⟨(hT _).1 (hS x hx).1, fun b => (hR b _).1 ((hS x hx).2 b)⟩
  · rintro ⟨h1, h2⟩
    have hx : x = e.chart.expand ((e.chart.expand.symm x).1, 0) +
        ∑ b, (e.chart.expand.symm x).2 b • e.chart.root b := by
      calc x = e.chart.expand (e.chart.expand.symm x) :=
            (e.chart.expand.apply_symm_apply x).symm
        _ = e.chart.expand ((e.chart.expand.symm x).1, 0) +
            e.chart.expand (0, (e.chart.expand.symm x).2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
        _ = e.chart.expand ((e.chart.expand.symm x).1, 0) +
            ∑ b, (e.chart.expand.symm x).2 b • e.chart.root b := by
          rw [e.chart.roots]
          rfl
    rw [hx]
    refine LocalModel.add_mem_geometricLattice C.B ((hT _).2 h1) ?_
    exact Finset.sum_induction _ (fun y => y ∈ C.geometricLattice)
      (fun _ _ => LocalModel.add_mem_geometricLattice C.B)
      (LocalModel.zero_mem_geometricLattice C.B) fun b _ => (hR b _).2 (h2 b)

end Langlands.Endoscopy.Weighted.Facet
