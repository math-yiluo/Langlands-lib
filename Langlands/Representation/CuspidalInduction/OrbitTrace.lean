import Langlands.Representation.CuspidalInduction.Terminal

/-! Orbit sums for a separated family. A map to the fiber at y which
commutes with its stabilizer extends to an equivariant map to the sum
over a finite orbit. Projecting back to y recovers the given map. -/
noncomputable section
namespace CuspidalInduction.SeparatedFamily
universe uk
variable {κ : Type uk} [Field κ]
open Langlands MulAction
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {P : X → Module.End κ V} (s : SeparatedFamily π P)

theorem compact_orbit [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (ck : IsCompact (K : Set G)) (y : X)
    (o : IsOpen (stabilizer G y : Set G)) : (orbit K y).Finite := by
  have eq : orbit K y = (fun g : G => g • y) '' (K : Set G) := by
    ext z
    exact ⟨fun ⟨k,hk⟩ => ⟨k.val,k.property,hk⟩,fun ⟨k,hk,e⟩ => ⟨⟨k,hk⟩,e⟩⟩
  rw [eq]
  apply ck.induction_on (p := fun S => ((fun g : G => g • y) '' S).Finite)
  · simp
  · intro A B sub hb
    exact hb.subset (Set.image_mono sub)
  · intro A B ha hb
    rw [Set.image_union]
    exact ha.union hb
  intro x _
  let U := {g : G | x⁻¹ * g ∈ stabilizer G y}
  have ho : IsOpen U := o.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ U := by
    change x⁻¹*x ∈ stabilizer G y
    rw [inv_mul_cancel]
    exact (stabilizer G y).one_mem
  refine ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx),?_⟩
  apply (Set.finite_singleton (x • y)).subset
  rintro _ ⟨g,hg,rfl⟩
  have e : (x⁻¹*g) • y = y := mem_stabilizer_iff.mp hg
  change g • y = x • y
  simpa only [← mul_smul,mul_inv_cancel_left] using congrArg (fun z => x • z) e

include s

theorem orbit_sum {U : Type*} [AddCommGroup U] [Module κ U]
    (ρ : Representation κ G U) {y : X} (fin : (orbit G y).Finite) (T : U →ₗ[κ] V)
    (fixed : ∀ g : G, g • y = y → ∀ v, T (ρ g v) = π g (T v))
    (at_y : ∀ v, P y (T v) = T v) :
    ∃ R : U →ₗ[κ] V, (∀ g v, R (ρ g v) = π g (R v)) ∧ ∀ v, P y (R v) = T v := by
  classical
  let _ := fin.fintype
  choose r hr using fun z : orbit G y => mem_orbit_iff.mp z.property
  let L (z : orbit G y) := (π (r z)).comp (T.comp (ρ (r z)⁻¹))
  have act (a b : G) (v : V) : π a (π b v) = π (a*b) v := by rw [map_mul,Module.End.mul_apply]
  have actU (a b : G) (v : U) : ρ a (ρ b v) = ρ (a*b) v := by rw [map_mul,Module.End.mul_apply]
  have formula (z : orbit G y) (g : G) (e : g • y = z.val) (v : U) :
      L z (ρ g v) = π g (T v) := by
    have h : ((r z)⁻¹*g) • y = y := by rw [mul_smul,e,← hr z,inv_smul_smul]
    change π (r z) (T (ρ (r z)⁻¹ (ρ g v))) = _
    rw [actU,fixed _ h,act,
      mul_inv_cancel_left]
  have trans (g : G) (z : orbit G y) (v : U) : L (g • z) (ρ g v) = π g (L z v) := by
    obtain ⟨w,rfl⟩ : ∃ w, ρ (r z) w = v :=
      ⟨ρ (r z)⁻¹ v,by rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one];rfl⟩
    rw [formula z _ (hr z),actU,
      formula (g • z) (g*r z) (by rw [mul_smul,hr];rfl),map_mul,Module.End.mul_apply]
  refine ⟨∑ z, L z,?_,?_⟩
  · intro g v
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
    exact (Equiv.sum_comp (MulAction.toPerm g) (fun z => L z (ρ g v))).symm.trans
      (Finset.sum_congr rfl fun z _ => trans g z v)
  intro v
  let u : orbit G y := ⟨y,mem_orbit_self _⟩
  rw [LinearMap.sum_apply,map_sum,Fintype.sum_eq_single u]
  · have e := formula u 1 (one_smul _ _) v
    simp only [map_one,Module.End.one_apply] at e
    rw [e,at_y]
  intro z ne
  have hz : P z.val (L z v) = L z v := by
    change P z.val (π (r z) (T _)) = _
    rw [← hr z,s.equivariant,at_y]
    rfl
  rw [← hz]
  exact s.orthogonal _ _ (fun e => ne (Subtype.ext e.symm)) _

end CuspidalInduction.SeparatedFamily
