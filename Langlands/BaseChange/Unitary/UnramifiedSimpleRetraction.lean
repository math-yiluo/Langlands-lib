import Langlands.BaseChange.Unitary.UnramifiedSimpleRootGeometry
import Langlands.BaseChange.Unitary.UnramifiedRelativeWeylReflectionsProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleRadicals
import Langlands.BaseChange.Unitary.UnramifiedBallModulus

/-! # The integral retraction onto a simple root group -/

noncomputable section

open MeasureTheory Topology Langlands.ClosedSemidirect

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData HeightShift
attribute [local instance] subgroupMeasurableSpace

universe u

section
variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]
  {i : Fin R.count} {s : B.WeylRepresentative}

namespace SimpleRetraction

private theorem height_level (hB : B.IsIwasawa) (i : Fin R.count) {g : G}
    (hg : g ∈ B.level.subgroup) : height hB i g = 0 := by
  simpa [value] using height_eq hB i 1 hg

/-- Volume one and local constancy characterize the level inside the simple group. -/
theorem level_of_zero (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hi : i ∈ R.simple) (hs : s.classOf = R.reflection i) (x : B.intertwiningRadical s)
    (hx : height hB i ((s.element : G)⁻¹ * x) = 0) : (x : G) ∈ B.level.subgroup := by
  obtain ⟨d, hd, hv⟩ := hb i hi s hs
  let U := B.intertwiningRadical s
  let f := fun y : U => height hB i ((s.element : G)⁻¹ * y)
  let A := f ⁻¹' ({0} : Set ℤ)
  let K := {y : U | (y : G) ∈ B.level.subgroup}
  let μ := levelHaarOn B.level U (B.isClosed_intertwiningRadical s)
  have he : A = {y | d y ≤ 0} := by
    ext y
    obtain ⟨p, κ, h, h'⟩ := hd y
    change height hB i ((s.element : G)⁻¹ * y) = 0 ↔ d y ≤ 0
    rw [h, height_eq hB i p κ.2, value, h']
    change R.root i (d y • R.coroot i) = 0 ↔ _
    rw [map_nsmul, R.coroot_pairing, nsmul_eq_mul]
    omega
  have hA : μ A = 1 := by rw [he]; simpa using (hv 0).2
  have hK : μ K = 1 := levelHaarOn_level _ _
  have hsub : K ⊆ A := fun _ h => height_level hB i
    (B.level.subgroup.mul_mem (B.level.subgroup.inv_mem s.mem_level) h)
  have hc : IsClosed K := B.level.openSubgroup.isClosed.preimage continuous_subtype_val
  have ho : IsOpen A := (isOpen_discrete _).preimage
    ((continuous_height hB i).comp (continuous_const.mul continuous_subtype_val))
  by_contra hn
  have hp := (ho.sdiff hc).measure_pos μ ⟨x, hx, hn⟩
  rw [measure_sdiff hsub hc.measurableSet.nullMeasurableSet (by simp [hK]), hA, hK,
    tsub_self] at hp
  exact lt_irrefl _ hp

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
private theorem cell_pair {u : B.borel.U} {x : B.intertwiningRadical s}
    (h : (u : G) * (x : G)⁻¹ ∈ B.cellRadical s.element) :
    ∃ p : B.borel.P, B.borel.projection p = 1 ∧
      (p : G) * (s.element : G)⁻¹ * x = (s.element : G)⁻¹ * u := by
  have hu := ((B.mem_cellRadical _ _).mp h).2
  refine ⟨B.borel.sectionU ⟨_, hu⟩, B.borel.projection_sectionU _, ?_⟩
  rw [Triple.sectionU_val]
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]

private theorem unique (D : RationalRootModel M R) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (u : B.borel.U) (x y : B.intertwiningRadical s)
    (hx : (u : G) * (x : G)⁻¹ ∈ B.cellRadical s.element)
    (hy : (u : G) * (y : G)⁻¹ ∈ B.cellRadical s.element) : x = y := by
  obtain ⟨p, _, hp⟩ := cell_pair hx
  obtain ⟨q, _, hq⟩ := cell_pair hy
  have h : (p, x) = (q, y) :=
    (unramifiedSimpleCellGeometry R M D i hi s hs).1.injective (hp.trans hq.symm)
  exact congrArg Prod.snd h

end SimpleRetraction

open SimpleRetraction

set_option maxHeartbeats 650000 in
/-- The factor on the integration subgroup gives the wall retraction. -/
theorem radicalDecomposition_of_balls (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hsq : ∀ j, R.reflection j * R.reflection j = 1) : UnramifiedRadicalDecomposition R M D := by
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  refine ⟨D.opposite_disjoint ν hν hP, ?_⟩
  intro j hj n hn
  have hn' : n.classOf⁻¹ = n.classOf := inv_eq_of_mul_eq_one_right (by rw [hn, hsq])
  refine ⟨?_, D.length_inclusions ν hν hP hj hn hn'⟩
  choose f hf using D.factor_cell ν hν hP n
  have h1 : f 1 = 1 := SimpleRetraction.unique D hj hn _ _ _ (hf 1) (by simp)
  have hmul (u v : B.borel.U) : f (u * v) = f u * f v := by
    apply SimpleRetraction.unique D hj hn _ _ _ (hf _)
    have he := D.cell_conj ν hν hP hj hn hn' (f u).property.1 (hf v)
    have h := (B.cellRadical n.element).mul_mem (hf u) he
    simpa only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h
  let ρ : B.borel.U →* B.intertwiningRadical n := ⟨⟨f, h1⟩, hmul⟩
  choose p hproj he using fun u => cell_pair (hf u)
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · let F := fun u => (p u, f u)
    let cell := fun t : B.borel.P × B.intertwiningRadical n =>
      (t.1 : G) * (n.element : G)⁻¹ * t.2
    have hc : IsEmbedding cell := (unramifiedSimpleCellGeometry R M D j hj n hn).1
    have hF : Continuous F := by
      rw [hc.continuous_iff, show cell ∘ F = fun u : B.borel.U => (n.element : G)⁻¹ * u from funext he]
      exact continuous_const.mul continuous_subtype_val
    exact hF.snd
  · intro x
    let u : B.borel.U := ⟨x, x.property.1⟩
    have hx : f u = x := SimpleRetraction.unique D hj hn u _ _ (hf _) (by simp [u])
    exact congrArg Subtype.val hx
  · intro u
    constructor
    · intro hu
      change f u = 1 at hu
      have h := hf u
      rw [hu, Subgroup.coe_one, inv_one, mul_one] at h
      exact ((B.mem_cellRadical _ _).mp h).2
    · intro hu
      apply SimpleRetraction.unique D hj hn u (f u) 1 (hf _)
      rw [Subgroup.coe_one, inv_one, mul_one, B.mem_cellRadical]
      exact ⟨u.property, hu⟩
  · intro u hu
    apply level_of_zero hB hb hj hn (f u)
    have hk := height_level hB j (B.level.subgroup.mul_mem
      (B.level.subgroup.inv_mem n.mem_level) hu)
    rw [← he u, mul_assoc, height_left, hproj] at hk
    simpa [value] using hk

end

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

/-- Integral radical geometry follows from the Iwasawa structure and the simple balls. -/
theorem unramifiedSimpleRootGeometry (R : RootData T) [NonarchimedeanGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) : UnramifiedSimpleRootGeometry R M D := by
  intro hB hb
  have hs := fun j => RootData.reflection_square j (unramifiedRelativeWeylReflections R M D).1
  have hd := radicalDecomposition_of_balls hB hb hs
  exact ⟨hd, rootModuli_of_balls hB hb hd hs⟩

end Langlands.BaseChange.Unitary.PrincipalSeries
