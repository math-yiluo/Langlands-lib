import Langlands.Endoscopy.Weighted.GeometricCompactHits
import Langlands.Endoscopy.Weighted.CyclicOrbitLabels

/-! # A common set of places for the compact stabilizer quotients -/

noncomputable section
universe u t w r
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace Langlands.Endoscopy.Weighted.LangSubgroup
section
variable {G : Type u} [Group G] (S : LangSubgroup G)

/-- On an integral coset, an integral fixed multiplier commuting with its
Frobenius defect fixes the coset. -/
theorem fixes_integral {x : G ⧸ S.fixed} (hx : x.out ∈ S.integral)
    {g : G} (hg : g ∈ S.fixed) (hc : Commute g (S.defect x)) : g • x = x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    have hy := (S.integral_out_mk y).mp hx
    rw [S.defect_mk] at hc
    change QuotientGroup.mk (g * y) = (QuotientGroup.mk y : G ⧸ S.fixed)
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    refine ⟨S.integral.mul_mem (S.integral.inv_mem hy) (S.integral.mul_mem hg.1 hy), ?_⟩
    rw [map_mul, map_inv, map_mul, hg.2]
    have h : g * (y / S.frob y) = y / S.frob y * g := hc.eq
    rw [div_eq_mul_inv] at h
    calc
      _ = y⁻¹ * ((y * (S.frob y)⁻¹) * g) * S.frob y := by group
      _ = _ := by rw [← h]; group
end

namespace OrbitFamily
variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  (R : OrbitFamily S J I) (K : ∀ i, Subgroup (J i))

/-- The stabilizer contains the fixed integral part of the centralizer
when the chosen representative is integral. -/
theorem fixed_le_level (i : V) (c : I i)
    (hx : ((R.place i).rep c).out ∈ (S i).integral) :
    (S i).fixed.comap (R.place i).embed ≤ R.level i c := by
  intro t ht
  apply (S i).fixes_integral hx ht
  rw [← (R.place i).equation]
  exact (Commute.all t ((R.place i).twist c)).map (R.place i).embed

variable (A : FrobeniusCentralizer R.center) (j : R.center)

/-- For a finite set of matching tuples, a single finite exceptional set
works simultaneously, and it may be enlarged at will. -/
theorem exists_levels [Finite (R.Index A j)]
    (hle : ∀ i c, R.level i c ≤ K i)
    (hfin : ∀ i c, (R.level i c).relIndex (K i) ≠ 0)
    (hfixed : ∀ᶠ i in cofinite, K i ≤ (S i).fixed.comap (R.place i).embed) :
    ∃ Z : Finset V, ∀ Z' : Finset V, Z ⊆ Z' → DegreeCut.Levels R A j K Z' := by
  have hi : ∀ᶠ i in cofinite, ∀ c : R.Index A j,
      ((R.place i).rep (c.val.val i)).out ∈ (S i).integral :=
    eventually_all.mpr fun c => c.val.property
  let bad := eventually_cofinite.mp (hfixed.and hi)
  refine ⟨bad.toFinset, fun Z' hZ => ⟨fun c i => hle i _, ?_, fun c i _ => hfin i _⟩⟩
  intro c i hout
  have h : K i ≤ (S i).fixed.comap (R.place i).embed ∧
      ∀ d : R.Index A j, ((R.place i).rep (d.val.val i)).out ∈ (S i).integral := by
    by_contra hn
    exact hout (hZ (bad.mem_toFinset.mpr hn))
  exact h.1.trans (R.fixed_le_level i _ (h.2 c))

/-- The same labels can be read through any specified family of local
bijections with the compact stabilizer quotients. -/
def labelEquiv (Z : Finset V) (H : DegreeCut.Levels R A j K Z) (c : R.Index A j)
    {L : ∀ i, I i → Type r} (e : ∀ i b, L i b ≃ K i ⧸ (R.level i b).subgroupOf (K i)) :
    (∀ i : Z, L i.val (c.val.val i.val)) ≃
      (R.productLevel K ⧸ (R.stabilizer c.val).subgroupOf (R.productLevel K)) :=
  (Equiv.piCongrRight fun i : Z => e i.val (c.val.val i.val)).trans
    (R.levelEquiv K c.val Z (H.outside c)).toEquiv.symm

/-- Reindex the compact hits of the geometric orbit table by local labels. -/
def hitEquiv {Λ : Type w} (D : R.DegreeCut A Λ) (Z : Finset V)
    {L : ∀ i, I i → Type r} (e : ∀ i b, L i b ≃ K i ⧸ (R.level i b).subgroupOf (K i)) :
    (Σ p : (D.truncation j).Index, ∀ i : Z, L i.val (p.1.val.val i.val)) ≃
      D.CompactHits j K Z :=
  Equiv.sigmaCongrRight fun p => Equiv.piCongrRight fun i => e i.val (p.1.val.val i.val)

end OrbitFamily
end Langlands.Endoscopy.Weighted.LangSubgroup
