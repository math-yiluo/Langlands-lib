import Langlands.Representation.CuspidalInduction.OrdinaryDepth

/-! Nonnegative real thresholds on every integer-valued apartment
with full derivative system. The upper bound on a counterexample
depends on the root direction. It does not assert discreteness of
all possible thresholds as the point varies. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Pointwise CategoryTheory.MonObj
namespace CuspidalInduction.OrdinaryDepth
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (B : IntegerValuationBuildingData v G)

theorem bound (one : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (der : AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i))
    (x : B.Apartment) (a : relativeRoots B.i) (r : ℝ) :
    ∃ s ≥ r, B.filtration x a s ≤ rootsAt B x (r ≤ ·) := by
  have hd : rootForm B.i a ∈ AffineRootSystem.derivativeRoots B.affineRoots :=
    der.symm ▸ Set.mem_range_self a
  obtain ⟨ψ,hψ,lin⟩ := AffineRootSystem.mem_derivativeRoots.mp hd
  obtain ⟨φ,m,d,t⟩ :=
    (B.isAffineRootSystemWithRankZero_affineRoots one).exists_le_apply hψ x r
  rw [lin] at d
  have h : B.apartment.affineRootGroup a φ ≤ rootsAt B x (r ≤ ·) := generator B m d t
  rw [KPApartmentData.affineRootGroup_eq_filtration d x] at h
  exact ⟨_,t,h⟩

theorem filtration_le (one : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (der : AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i))
    (x : B.Apartment) (a : relativeRoots B.i) {r : ℝ} (hr : 0 ≤ r) :
    B.filtration x a r ≤ rootsAt B x (r ≤ ·) := by
  obtain ⟨s,_,high⟩ := bound B one der x a r
  let bad : Set (rationalPoints G) := {u | u ∈ B.filtration x a r ∧ u ∉ rootsAt B x (r ≤ ·)}
  let values := B.reflectionFunctional a '' bad
  have fin : values.Finite := by
    refine (B.finite_bounded_reflectionFunctionals_of_oppositePairs
      B.hasOppositeFactorPairs a x s).subset ?_
    rintro _ ⟨u,⟨h,n⟩,rfl⟩
    have hu := B.filtration_le_rootGroup x a r h
    have ne : u ≠ 1 := fun e => n (e.symm ▸ (rootsAt B x (r ≤ ·)).one_mem)
    have lo := (KPApartmentData.mem_filtration.mp h).2
    rw [← B.coe_reflectionFunctional_apply hu ne x, WithTop.coe_le_coe] at lo
    refine ⟨u,hu,ne,rfl,?_⟩
    rw [abs_of_nonneg (hr.trans lo)]
    apply le_of_not_gt
    intro e
    apply n
    apply high
    exact KPApartmentData.mem_filtration.mpr
      ⟨hu, (WithTop.coe_le_coe.mpr e.le).trans_eq (B.coe_reflectionFunctional_apply hu ne x)⟩
  intro g hg
  by_contra empty
  obtain ⟨_,⟨u,hu,rfl⟩,maximal⟩ :=
    Set.exists_max_image values (fun ψ => ψ x) fin ⟨_,g,⟨hg,empty⟩,rfl⟩
  obtain ⟨w,hw,n,lt⟩ := improve B x hr a hu.1 hu.2
  exact lt.not_ge (maximal _ ⟨w,⟨hw,n⟩,rfl⟩)

theorem generated (one : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (der : AffineRootSystem.derivativeRoots B.affineRoots = Set.range (rootForm B.i))
    (x : B.Apartment) {r : ℝ} (hr : 0 ≤ r) :
    (⨆ a : relativeRoots B.i, B.filtration x a r) = rootsAt B x (r ≤ ·) := by
  apply le_antisymm (iSup_le fun a => filtration_le B one der x a hr)
  unfold rootsAt
  refine iSup_le fun a => iSup_le fun ψ => iSup_le fun _ => iSup_le fun d =>
    iSup_le fun t => le_iSup_of_le a ?_
  change B.apartment.affineRootGroup a ψ ≤ _
  rw [KPApartmentData.affineRootGroup_eq_filtration d x]
  exact B.apartment.filtration_antitone x a t

end CuspidalInduction.OrdinaryDepth
