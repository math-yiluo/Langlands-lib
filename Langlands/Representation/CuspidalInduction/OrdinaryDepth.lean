import Langlands.Geometry.Building.IntegerValuationNonnegativeRootGenerators
import Langlands.Geometry.Building.IntegerValuationExtendedAffineRoots

/-! A depth cut in the ordinary affine root system. A valuation jump for a
multipliable gradient need not itself be an ordinary affine root. At a
missing jump, remove the doubled affine root group at twice the value. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

def rootsAt (x : B.Apartment) (accept : ℝ → Prop) : Subgroup (rationalPoints G) :=
  ⨆ (a : relativeRoots B.i) (ψ : B.Apartment →ᵃ[ℝ] ℝ)
    (_ : ψ ∈ B.affineRoots) (_ : ψ.linear = rootForm B.i a)
    (_ : accept (ψ x)), B.affineRootGroup a ψ

theorem generator {x : B.Apartment} {accept : ℝ → Prop} {a : relativeRoots B.i}
    {ψ : B.Apartment →ᵃ[ℝ] ℝ} (mem : ψ ∈ B.affineRoots)
    (lin : ψ.linear = rootForm B.i a) (test : accept (ψ x)) :
    B.affineRootGroup a ψ ≤ rootsAt B x accept := by
  unfold rootsAt
  exact le_iSup_of_le a (le_iSup_of_le ψ (le_iSup_of_le mem
    (le_iSup_of_le lin (le_iSup_of_le test le_rfl))))

theorem jump (a : relativeRoots B.i) {g : rationalPoints G}
    (hg : g ∈ B.rootGroup a) (ne : g ≠ 1) :
    B.apartment.affineRootGroupPlus a (B.reflectionFunctional a g) ≠
      B.affineRootGroup a (B.reflectionFunctional a g) := by
  intro e
  have h := B.mem_affineRootGroup_reflectionFunctional hg ne
  rw [← e, B.mem_affineRootGroupPlus_iff_reflectionFunctional
    (B.reflectionFunctional_linear a g)] at h
  exact lt_irrefl _ ((h.resolve_left ne).2.2 (Classical.arbitrary B.Apartment))

theorem improve (x : B.Apartment) {r : ℝ} (hr : 0 ≤ r) (a : relativeRoots B.i)
    {g : rationalPoints G} (hg : g ∈ B.filtration x a r)
    (bad : g ∉ rootsAt B x (r ≤ ·)) :
    ∃ u ∈ B.filtration x a r, u ∉ rootsAt B x (r ≤ ·) ∧
      B.reflectionFunctional a g x < B.reflectionFunctional a u x := by
  have ne : g ≠ 1 := fun e => bad (e.symm ▸ (rootsAt B x (r ≤ ·)).one_mem)
  have hg' := B.filtration_le_rootGroup x a r hg
  let ψ := B.reflectionFunctional a g
  have lin : ψ.linear = rootForm B.i a := B.reflectionFunctional_linear a g
  have mem : g ∈ B.affineRootGroup a ψ := B.mem_affineRootGroup_reflectionFunctional hg' ne
  have test : r ≤ ψ x := by
    have t := (KPApartmentData.mem_filtration.mp hg).2
    rw [← B.coe_reflectionFunctional_apply hg' ne x] at t
    exact WithTop.coe_le_coe.mp t
  have missing : ψ ∉ B.affineRoots := fun p => bad (generator B p lin test mem)
  have j := jump B a hg' ne
  have ha : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i := by
    by_contra hn
    exact missing (B.apartment.mem_affineRoots_of_not_double_root hn lin j)
  have dbl : (2 : ℝ) • ψ ∈ B.affineRoots :=
    (B.mem_or_two_smul_mem_affineRoots (ψ := ψ) ⟨a,lin,j⟩).resolve_left missing
  have lin2 : ((2 : ℝ) • ψ).linear = rootForm B.i ⟨_,ha⟩ := by
    rw [AffineMap.smul_linear, lin, rootForm_nsmul a.property 2 ha]
    norm_num
  have test2 : r ≤ ((2 : ℝ) • ψ) x := by
    change r ≤ 2 * ψ x
    linarith
  obtain ⟨u,hu,w,hw,e⟩ :=
    B.apartment.affineRootGroup_subset_mul_double_of_not_mem_affineRoots ha lin missing mem
  change u * w = g at e
  have hw' : w ∈ rootsAt B x (r ≤ ·) := generator B dbl lin2 test2 hw
  have hu' : u ∉ rootsAt B x (r ≤ ·) :=
    fun p => bad (e ▸ (rootsAt B x (r ≤ ·)).mul_mem p hw')
  have hne : u ≠ 1 := fun e => hu' (e.symm ▸ (rootsAt B x (r ≤ ·)).one_mem)
  have hlt := ((B.mem_affineRootGroupPlus_iff_reflectionFunctional lin).mp hu).resolve_left hne
  refine ⟨u,?_,hu',hlt.2.2 x⟩
  have h := B.apartment.affineRootGroupPlus_le a ψ hu
  rw [KPApartmentData.affineRootGroup_eq_filtration lin x] at h
  exact B.apartment.filtration_antitone x a test h

end CuspidalInduction.OrdinaryDepth
