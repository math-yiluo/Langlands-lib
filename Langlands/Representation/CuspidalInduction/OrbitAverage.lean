import Langlands.Representation.CuspidalInduction.Averages
/-! Averages on arbitrary compact subgroups, including radicals with no
interior in the ambient group. All calculations take place on actual finite
orbits in the given smooth representation. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Compact.CharZero
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {W : Type w} [AddCommGroup W] [Module κ W]

/-- Unit orbit sizes are retained for all subgroups, including dense
subgroups of a compact group. The topology is needed only at construction. -/
structure OrbitGroup (π : Representation κ G V) where
  H : Subgroup G
  bound : ∀ J : Subgroup G, J ≤ H →
    (∀ x, Finite (orbit (π.comp J.subtype) x) ∧
      IsUnit (Nat.card (orbit (π.comp J.subtype) x) : κ)) ∧
    ∃ f : Module.End κ V, ∀ v, f v = orbitMean (π.comp J.subtype) v

namespace OrbitGroup
variable (A B : OrbitGroup π)

theorem finite (v : V) : Finite (orbit (π.comp A.H.subtype) v) := ((A.bound _ le_rfl).1 v).1

theorem unit (v : V) : IsUnit (Nat.card (orbit (π.comp A.H.subtype) v) : κ) :=
  ((A.bound _ le_rfl).1 v).2

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
open Langlands.Compact

theorem units_le {K H : Subgroup G} (sub : K ≤ H)
    (comp : IsCompact (H : Set G)) (units : InvertibleProOrder κ H)
    (closed : IsClosed (K : Set G)) : InvertibleProOrder κ K := by
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp comp
  let L := K.comap H.subtype
  have h : IsCompact (L : Set H) := (closed.preimage continuous_subtype_val).isCompact
  have e : L.map H.subtype = K := by
    ext g
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    exact fun hg => ⟨⟨g,sub hg⟩,hg,rfl⟩
  have u := (units.subgroup L).map h H.subtype continuous_subtype_val
  rwa [e] at u

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem orbit_closure (smooth : IsSmooth π) (J : Subgroup G) (v : V) :
    orbit (π.comp J.topologicalClosure.subtype) v = orbit (π.comp J.subtype) v := by
  ext w
  constructor
  · rintro ⟨⟨g,hg⟩,rfl⟩
    obtain ⟨U,hU⟩ := smooth v
    have ho : IsOpen ((fun t => g⁻¹*t) ⁻¹' (U : Set G)) :=
      U.isOpen.preimage (continuous_const.mul continuous_id)
    obtain ⟨t,ht,hj⟩ := mem_closure_iff.mp (show g ∈ closure (J : Set G) from hg) _ ho (by simp)
    refine ⟨⟨t,hj⟩,?_⟩
    change π t v = π g v
    have h : π (g⁻¹*t) v = v := hU ⟨_,ht⟩
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] using congrArg (π g) h
  rintro ⟨g,rfl⟩
  exact ⟨⟨g.val,J.le_topologicalClosure g.property⟩,rfl⟩

def ofCompact (smooth : IsSmooth π) (H : Subgroup G) (hc : IsCompact (H : Set G))
    (units : InvertibleProOrder κ H) : OrbitGroup π where
  H := H
  bound J h := by
    have le := J.topologicalClosure_minimal h hc.isClosed
    have cl := J.isClosed_topologicalClosure
    have cp := hc.of_isClosed_subset cl le
    have hu := units_le le hc units cl
    refine ⟨fun x => ?_,normalizedAverage π smooth _ cp hu,fun v => ?_⟩
    · rw [← orbit_closure smooth J x]
      exact ⟨finite_restrictedOrbit π smooth _ cp x,isUnit_card_restrictedOrbit π smooth _ cp hu x⟩
    exact congrArg (fun S : Set V => (Nat.card S : κ)⁻¹ • ∑ᶠ x : S, x.val)
      (orbit_closure smooth J v)
end

def part (H : Subgroup G) (h : H ≤ A.H) : OrbitGroup π where
  H := H
  bound J le := A.bound J (le.trans h)

def avg : Module.End κ V where
  toFun := orbitMean (π.comp A.H.subtype)
  map_add' x y := by
    obtain ⟨f,h⟩ := (A.bound _ le_rfl).2
    rw [← h,← h,← h,map_add]
  map_smul' c x := by
    obtain ⟨f,h⟩ := (A.bound _ le_rfl).2
    rw [← h,← h,map_smul]
    rfl

theorem matches_compact (x : V) : A.avg x = orbitMean (π.comp A.H.subtype) x := rfl

theorem onOpen [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [TotallyDisconnectedSpace G] (smooth : IsSmooth π) (U : CompactOpenData κ G) :
    (ofCompact smooth U.H U.compact U.units).avg = U.avg smooth := by
  apply LinearMap.ext
  intro v
  rfl

theorem fixed (v : V) : A.avg v ∈ fixedVectors π A.H := by
  let _ := A.finite v
  exact orbitMean_invariant (π.comp A.H.subtype) v

theorem left {g : G} (hg : g ∈ A.H) (v : V) : π g (A.avg v) = A.avg v :=
  A.fixed v ⟨g,hg⟩

theorem right {g : G} (hg : g ∈ A.H) (v : V) : A.avg (π g v) = A.avg v :=
  orbitMean_apply (π.comp A.H.subtype) ⟨g,hg⟩ _

theorem test (T : V →ₗ[κ] W) (v : V) (w : W)
    (h : ∀ g ∈ A.H, T (π g v) = w) : T (A.avg v) = w := by
  classical
  let ρ := π.comp A.H.subtype
  let _ := A.finite v
  let _ := Fintype.ofFinite (orbit ρ v)
  have hc : (Fintype.card (orbit ρ v) : κ) ≠ 0 := by rw [← Nat.card_eq_fintype_card]; exact (A.unit v).ne_zero
  have he (x : orbit ρ v) : T x.val = w := by
    obtain ⟨g,hg⟩ := x.property
    rw [← hg]
    exact h _ g.property
  change T (orbitMean ρ v) = w
  rw [orbitMean_eq_finiteMean]
  simp only [finiteMean,map_smul,map_sum,he,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul κ,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem id {v : V} (hv : v ∈ fixedVectors π A.H) : A.avg v = v :=
  A.test LinearMap.id v v fun g hg => hv ⟨g,hg⟩

theorem nested (h : A.H ≤ B.H) (v : V) :
    A.avg (B.avg v) = B.avg v ∧ B.avg (A.avg v) = B.avg v :=
  ⟨A.id (fun g => B.left (h g.property) _),A.test B.avg _ _ (fun _ hg => B.right (h hg) _)⟩

theorem commutes (T : Module.End κ V)
    (h : ∀ g ∈ A.H, ∀ w, T (π g w) = π g (T w)) (v : V) :
    T (A.avg v) = A.avg (T v) := by
  have hv : T (A.avg v) ∈ fixedVectors π A.H := by
    intro g
    change π g.val (T (A.avg v)) = _
    rw [← h _ g.property, A.left g.property]
  rw [← A.id hv]
  apply A.test (A.avg.comp T)
  intro g hg
  rw [LinearMap.comp_apply,h g hg,A.right hg]

theorem belongs (S : Submodule κ V) (v : V) (h : ∀ g ∈ A.H, π g v ∈ S) :
    A.avg v ∈ S :=
  (Submodule.Quotient.mk_eq_zero S).mp (A.test S.mkQ v 0 fun g hg =>
    (Submodule.Quotient.mk_eq_zero S).mpr (h g hg))

theorem transport (g : G) (equiv : ∀ a, a ∈ A.H ↔ g*a*g⁻¹ ∈ B.H) (v : V) :
    B.avg (π g v) = π g (A.avg v) := by
  have eq (a) : π (g*a*g⁻¹) (π g v) = π g (π a v) := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,Module.End.mul_apply]
  have same : B.avg (π g (A.avg v)) = B.avg (π g v) := by
    apply A.test (B.avg.comp (π g))
    intro a ha
    change B.avg (π g (π a v)) = _
    rw [← eq a, B.right ((equiv _).mp ha)]
  rw [← same]
  apply B.id
  intro b
  let a := g⁻¹ * b.val * g
  have he : g*a*g⁻¹ = b.val := by simp [a,mul_assoc]
  have ha := (equiv a).mpr (by rw [he]; exact b.property)
  change π b.val (π g (A.avg v)) = _
  rw [← he, ← Module.End.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,
    Module.End.mul_apply,A.left ha]

end OrbitGroup
end CuspidalInduction
