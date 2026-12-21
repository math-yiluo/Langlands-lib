import Langlands.Representation.RealReductive.CayleyWallFamily

/-! # Reversing a singular simple root orthogonal to a Cayley wall -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {S : Finset (t →ₗ[ℝ] ℂ)} {β γ lam : t →ₗ[ℝ] ℂ}
set_option maxHeartbeats 1600000

/-- The chamber conditions on the parameter at a compact-regular wall.
`S` omits the distinguished positive root `β`. -/
def IsCompactRegularWall (R : RealReductiveGroup A G) {t : LieSubalgebra ℝ R.lieAlgebra}
    (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) : Prop :=
  let Δ := ((insert β S : Finset _) : Set _)
  R.IsPositiveSystem t Δ ∧ IsSimpleRoot Δ β ∧ β ∉ S ∧ R.IsDominant t Δ lam ∧
    R.rootPairing t lam β = 0 ∧ R.IsAnalyticallyIntegral t (lam - rho Δ) ∧
    R.IsRegularOnCompactRoots lam

/-- Reverse one root of a finite set of positive roots. -/
def reverseWallRoot {V : Type*} [Neg V] (S : Finset V) (γ : V) : Finset V :=
  insert (-γ) (S.erase γ)

section Reversal
local notation "Δ" => ((insert β S : Finset _) : Set (t →ₗ[ℝ] ℂ))
local notation "S'" => reverseWallRoot S γ
local notation "Δ'" => ((insert β S' : Finset _) : Set (t →ₗ[ℝ] ℂ))
local notation "N" => R.compactCartanCorootGenerator β
local notation "c" => R.compactCartanCorootEvaluation β

private theorem neg_notMem_chamber (hΔ : R.IsPositiveSystem t Δ) (hg : γ ∈ S) : -γ ∉ Δ := by
  obtain ⟨X,_,he⟩ := hΔ
  have hp : γ ∈ R.positiveRootsOf t X := he ▸ (show γ ∈ Δ from Finset.mem_insert_of_mem hg)
  rw [he]
  intro hn
  have hpos := hn.2
  rw [LinearMap.neg_apply,Complex.neg_im] at hpos
  exact (neg_neg_of_pos hp.2).not_gt hpos

private theorem reverseWallRoot_insert (hb : β ∉ S) (hg : γ ∈ S) :
    Δ' = reversePositiveRoot Δ γ := by
  have hne : β ≠ γ := fun he => hb (he.symm ▸ hg)
  rw [reverseWallRoot,reversePositiveRoot,Finset.coe_insert,Finset.coe_insert,
    Finset.coe_erase,Finset.coe_insert]
  ext x
  simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  grind

private theorem simple_reverse_of_orthogonal (hI : R.IsInnerType) (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hs : IsSimpleRoot Δ β) (hb : β ∉ S)
    (hg : γ ∈ S) (hs' : IsSimpleRoot Δ γ) (ho : c γ = 0)
    (hp : R.IsPositiveSystem t Δ') : IsSimpleRoot Δ' β := by
  have hbad : ¬R.IsRoot t (β + γ) := by
    intro ha
    have hr := IsPositiveSystem.isRoot R t hΔ hs.1
    have he := R.isRoot_compactCartanReflectWeight hI ht hr ha
    rw [map_add,R.compactCartanReflectWeight_self ht hr,R.compactCartanReflectWeight_apply,
      ho,zero_smul,sub_zero] at he
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ he with hn | hn
    · exact hs'.2 _ hs.1 _ hn (by abel)
    · exact hs.2 _ hs'.1 _ hn (by abel)
  refine ⟨Finset.mem_insert_self _ _,?_⟩
  rw [reverseWallRoot_insert hb hg] at hp ⊢
  rintro x hx y hy he
  have hrx := IsPositiveSystem.isRoot R t hp hx
  have hry := IsPositiveSystem.isRoot R t hp hy
  rcases hx with rfl | hx
  · exact hbad ((show y = β + γ by rw [he]; abel) ▸ hry)
  rcases hy with rfl | hy
  · exact hbad ((show x = β + γ by rw [he]; abel) ▸ hrx)
  exact hs.2 x hx.1 y hy.1 he

/-- The sign on the distinguished coroot is unchanged by reversal of
another positive root orthogonal to it. -/
theorem wallResidualSign_reverseWallRoot (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hb : β ∉ S) (hg : γ ∈ S) (ho : c γ = 0) :
    wallResidualSign S' β lam = wallResidualSign S β lam := by
  have hn := neg_notMem_chamber hΔ hg
  have hnb : β ∉ S' := by
    simp only [reverseWallRoot,Finset.mem_insert,Finset.mem_erase]
    exact fun h => h.elim (fun e => hn (Finset.mem_insert.mpr (.inl e.symm))) (fun h => hb h.2)
  have hng : -γ ∉ S.erase γ := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h))
  have hpair : wallPairedRoots S' β = wallPairedRoots S β := by
    ext x
    simp only [wallPairedRoots,reverseWallRoot,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
    have ho' : c (-γ) = 0 := by rw [map_neg,ho,neg_zero]
    grind
  have hv : γ N = 0 := wallOrthogonalRoot_generator_eq_zero ht hΔ (Finset.mem_filter.mpr ⟨hg,ho⟩)
  have he : rho Δ' N = rho Δ N := by
    simp only [rho, finsum_mem_coe_finset,LinearMap.smul_apply,LinearMap.sum_apply]
    rw [Finset.sum_insert hnb,Finset.sum_insert hb,reverseWallRoot,Finset.sum_insert hng,
      LinearMap.neg_apply,hv,neg_zero,zero_add,← Finset.sum_erase_add _ (fun x => x N) hg,hv,add_zero]
  simp only [wallResidualSign,wallResidualWeight,hpair,LinearMap.add_apply,LinearMap.sub_apply,
    map_smul,he]

/-- Reversing a second, orthogonal singular simple root keeps the
parameter on the same compact-regular wall. -/
theorem IsCompactRegularWall.reverse [ConnectedSpace G] (h : R.IsCompactRegularWall S β lam)
    (ht : R.IsCompactCartan t) (hg : γ ∈ S) (hs' : IsSimpleRoot Δ γ) (ho : c γ = 0)
    (hz' : R.rootPairing t lam γ = 0) : R.IsCompactRegularWall S' β lam := by
  obtain ⟨hΔ,hs,hb,hd,hz,hi,hr⟩ := h
  obtain ⟨_,_,_,_,_,hlim⟩ := exists_adjacent_limits_simpleWallShift.{u,v,0}
    ht hΔ hs' hd hz' hi (fun hc => hr γ hc hz')
  have hp : R.IsPositiveSystem t Δ' := by
    rw [reverseWallRoot_insert hb hg]
    exact hlim.2.2.1
  refine ⟨hp,simple_reverse_of_orthogonal R.isInnerType_of_connectedSpace ht hΔ hs hb hg hs' ho hp,
    ?_,?_,hz,?_,hr⟩
  · simp only [reverseWallRoot,Finset.mem_insert,Finset.mem_erase]
    exact fun h => h.elim (fun e => neg_notMem_chamber hΔ hg (Finset.mem_insert.mpr (.inl e.symm)))
      (fun h => hb h.2)
  · rw [reverseWallRoot_insert hb hg]
    exact hd.reversePositiveRoot_of_zero ht hz'
  · obtain ⟨P,hP,hPe⟩ := CuspidalWeyl.finite_system ht hΔ
    obtain ⟨Q,hQ,hQe⟩ := CuspidalWeyl.finite_system ht hp
    rw [← hPe] at hi
    rw [← hQe]
    exact CuspidalWeyl.change_integral ht hP hQ hi
end Reversal

end Langlands.RealReductive.RealReductiveGroup
