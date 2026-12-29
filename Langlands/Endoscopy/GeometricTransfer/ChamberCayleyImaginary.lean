import Langlands.Endoscopy.GeometricTransfer.ChamberCayleySplit

/-! # Imaginary sectors on Cartans of the next split rank -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open ArchOrbital.Chamber Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}

namespace Source
variable (T : Source R H P)

/-- Only the imaginary roots among the singular positive roots are retained. -/
abbrev ImaginaryIndex := {i : Fin T.roots.card // R.IsImaginaryCartanRoot H (T.root i)}

def imaginaryForm (i : T.ImaginaryIndex) : R.cartanZeroLieAlgebra H →L[ℝ] ℝ :=
  Complex.imCLM.comp (rootCLM (T.root i.val))

private theorem independent (i j : T.ImaginaryIndex) (hne : i ≠ j) (a b : ℝ)
    (h : a • T.imaginaryForm i + b • T.imaginaryForm j = 0) : a = 0 ∧ b = 0 := by
  have h1 : T.root j.val ≠ T.root i.val := fun e => hne (Subtype.ext (T.root_injective e.symm))
  have h2 : T.root j.val ≠ -T.root i.val := fun e => T.pos.2.1 _ (T.positive i) (e ▸ T.positive j)
  obtain ⟨k, hk⟩ := exists_independent_rootComponent T.connected T.cartan i.property j.property.1 h1 h2
  cases k with
  | false => exact hk a b h
  | true =>
    have hz : rootComponentCLM (T.root j.val) true = 0 := by
      ext z
      exact j.property.2 _
    have he := hk 0 1 (by rw [zero_smul, hz, smul_zero, add_zero])
    exact (one_ne_zero he.2).elim

/-- The arrangement for the imaginary regular set at the base point. -/
def imaginaryWalls : Walls (R.cartanZeroLieAlgebra H) where
  I := T.ImaginaryIndex
  form := T.imaginaryForm
  ne i := by
    obtain ⟨Z, hZ⟩ := exists_apply_cartanZeroToCartan_ne_zero T.connected T.cartan i.property.1
    intro h
    exact hZ (Complex.ext (i.property.2 _) (DFunLike.congr_fun h Z))
  independent := T.independent

theorem imaginary_regular_iff : ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
    T.x * R.rhoCoverExp T.connected T.cartan T.pos z ∈ R.rhoCoverImaginaryRegularSet H P ↔
      z ∈ T.imaginaryWalls.regular := by
  obtain ⟨ρ, hp, hρ⟩ := exists_ball_chartRoot T.x
  filter_upwards [Metric.ball_mem_nhds _ hp] with z hz
  constructor
  · intro h
    change ∀ i : T.ImaginaryIndex, T.imaginaryForm i z ≠ 0
    intro i he
    apply h _ (T.positive i.val) i.property
    rw [cartanRootCharacter_mul_rhoCoverExp T.connected T.cartan T.pos i.property.1,
      T.singular, show T.root i.val (R.cartanZeroToCartan H z) = 0 from
        Complex.ext (i.property.2 _) he, Complex.exp_zero, one_mul]
  · intro h β hb him he
    rw [cartanRootCharacter_mul_rhoCoverExp_eq_chartRoot T.connected T.cartan T.pos _ hb,
      chartRoot_eq_one_iff hρ hz hb, chartRoot_zero] at he
    obtain ⟨i, rfl⟩ := T.exists_index hb he.1
    exact h (⟨i, him⟩ : T.ImaginaryIndex) (congrArg Complex.im he.2)

/-- Values in each nonempty imaginary sector can be read on an outside
chart, independent of the test. Only regular points are used. -/
def Charted (B : EllipticFamily charts) (φ : A.Q → R.zeroGroup → ℂ) : Prop :=
  ∀ c, (T.imaginaryWalls.sector c).Nonempty → ∃ d, B.Outside d ∧
    ∃ N : R.cartanZeroLieAlgebra H →ₗ[ℝ] (charts d).E, ∀ x, ∃ b,
      SectorValue T.connected T.cartan T.pos T.x T.ν (φ x) LinearMap.id T.imaginaryWalls c b
        ((charts d).extend x ∘ N)

end Source

namespace Wall
variable (L : Wall R H H' P P') (y : R.rhoCover H' P')

def transformedSource : Source R H' P' where
  connected := L.connected
  cartan := L.cartan'
  pos := L.pos'
  x := y
  d := L.d
  μ := L.μ
  haar := L.haar
  h := L.h'
  haarH := L.haarH'
  right := L.right'
  ν := L.ν'
  compatible := L.compatible'

variable {L y}

theorem OnRay.imaginary_regular {Y : R.cartanZeroLieAlgebra H'} (h : L.OnRay y Y) :
    Y ∈ (L.transformedSource y).imaginaryWalls.regular := by
  let T := L.transformedSource y
  obtain ⟨t, ht, hs, he⟩ := (h.and (L.simple.and ((Source.tends Y).eventually
    T.imaginary_regular_iff))).exists
  have hr : t • Y ∈ T.imaginaryWalls.regular := he.mp (ht ▸ hs.2.2.2)
  intro i hi
  apply hr i
  rw [map_smul, hi, smul_zero]

theorem OnRay.branch {X : R.cartanZeroLieAlgebra H} (h : L.OnRay y (L.project X))
    {φ : A.Q → R.zeroGroup → ℂ} (hc : (L.transformedSource y).Charted B φ) :
    ∃ J : L.Branch B (L.project X), ∀ x, ∃ b, J.Reads y (φ x) x b := by
  obtain ⟨d, hd, N, he⟩ := hc _ ⟨L.project X, h.imaginary_regular, rfl⟩
  exact L.exists_branch h.imaginary_regular hd N he

end Wall

namespace Source.Coordinates
variable {T : Source R H P} (C : T.Coordinates U)

/-- It suffices to have a system of ordinary chart identities for Cartans
one split rank higher above the same group element. -/
theorem across_of_charted [FiniteDimensional ℝ U] {F : Set C.walls.I → A.Q → U → ℂ}
    (φ : A.Q → R.zeroGroup → ℂ) (hs : ∀ x, R.schwartzSpace T.d (φ x))
    (hf : ∀ c x, ContDiffAt ℝ ∞ (F c x) 0)
    (he : ∀ x, ∃ a : ℂ, a ≠ 0 ∧ ∀ c,
      SectorValue T.connected T.cartan T.pos T.x T.ν (φ x) C.M C.walls c a (F c x))
    (ht : ∀ (K : LieSubalgebra ℝ R.lieAlgebra) (Q : Finset (K →ₗ[ℝ] ℂ)) (S : Source R K Q),
      R.splitRank K = R.splitRank H + 1 → S.d = T.d → S.μ = T.μ →
        S.x.val.1.val = T.x.val.1.val → S.Charted B φ) : Across B C.walls F := by
  refine Expansion.across (C := C) ⟨φ, hs, hf, he, ?_⟩
  intro X _ K Q L y hr hd hμ _ _ _ hy _ _ h
  exact h.branch (ht K Q (L.transformedSource y) hr hd hμ hy)

end Source.Coordinates
end Langlands.Endoscopy.GeometricTransfer.Cayley
