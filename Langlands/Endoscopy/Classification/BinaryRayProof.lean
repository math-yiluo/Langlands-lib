import Langlands.Endoscopy.Classification.BinaryRay
import Langlands.Endoscopy.Classification.BinaryParameterProof
import Langlands.Endoscopy.Classification.BinaryTransferProof

/-! # Extending the binary trace comparison from a ray -/
noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Parameter LocalKind Langlands.Aubert.Twisted
universe u v w i g r o a

namespace BinaryTrace

/-- Right translation by a unit preserves the space of elements annihilated
by all forward translates of the functional, hence acts bijectively on it. -/
theorem recover_zero {R : Type*} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    (f : R →ₗ[ℂ] ℂ) (x z : R) (hz : IsUnit z) (N : ℕ)
    (h : ∀ n ≥ N, f (x * z ^ n) = 0) : f x = 0 := by
  let S : Submodule ℂ R := ⨅ n : ℕ, LinearMap.ker (f.comp (LinearMap.mulRight ℂ (z ^ n)))
  have mem (y : R) : y ∈ S ↔ ∀ n : ℕ, f (y * z ^ n) = 0 := by
    rw [show S = _ from rfl, Submodule.mem_iInf]
    rfl
  have hs : ∀ y ∈ S, y * z ∈ S := by
    intro y hy
    rw [mem] at *
    intro n
    rw [mul_assoc, ← pow_succ']
    exact hy _
  let u := (LinearMap.mulRight ℂ z).restrict (p := S) (q := S) (fun {y} hy => hs y hy)
  have hsurj : Function.Surjective u := by
    apply LinearMap.injective_iff_surjective.mp
    intro y y' he
    exact Subtype.ext (hz.mul_right_cancel (congrArg Subtype.val he))
  have back (y : R) (hy : y * z ∈ S) : y ∈ S := by
    obtain ⟨w,hw⟩ := hsurj ⟨y * z,hy⟩
    exact (show w.val = y from hz.mul_right_cancel (congrArg Subtype.val hw)) ▸ w.property
  have start : x * z ^ N ∈ S := by
    rw [mem]
    intro n
    rw [mul_assoc, ← pow_add]
    exact h _ (Nat.le_add_right N n)
  have drop (n : ℕ) (hn : x * z ^ n ∈ S) : x ∈ S := by
    induction n with
    | zero => simpa using hn
    | succ n ih => rw [pow_succ, ← mul_assoc] at hn; exact ih (back _ hn)
  simpa using (mem x).mp (drop N start) 0

/-- The finite family and its comparator can be treated as one element
of a product of endomorphism algebras. -/
theorem recover_traces {T : Type*} [Group T] {I : Type*} [Fintype I]
    {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, FiniteDimensional ℂ (M i)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : ∀ i, Representation ℂ T (M i)) (σ : Representation ℂ T V)
    (w z : T) (N : ℕ) (h : ∀ n ≥ N, ∑ i, LinearMap.trace ℂ (M i) (ρ i (w * z ^ n)) =
      LinearMap.trace ℂ V (σ (w * z ^ n))) :
    ∑ i, LinearMap.trace ℂ (M i) (ρ i w) = LinearMap.trace ℂ V (σ w) := by
  let R := (∀ i, Module.End ℂ (M i)) × Module.End ℂ V
  let r : T →* R := (MonoidHom.pi ρ).prod σ
  let f : R →ₗ[ℂ] ℂ := {
    toFun := fun x => ∑ i, LinearMap.trace ℂ (M i) (x.1 i) - LinearMap.trace ℂ V x.2
    map_add' := by
      intro x y
      change ∑ i, LinearMap.trace ℂ (M i) (x.1 i + y.1 i) - LinearMap.trace ℂ V (x.2 + y.2) = _
      simp only [map_add, Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro c x
      change ∑ i, LinearMap.trace ℂ (M i) (c • x.1 i) - LinearMap.trace ℂ V (c • x.2) = _
      simp only [map_smul, RingHom.id_apply,
        smul_sub, Finset.smul_sum] }
  apply sub_eq_zero.mp
  apply recover_zero f (r w) (r z) (Group.isUnit z |>.map r) N
  intro n hn
  rw [← map_pow, ← map_mul]
  exact sub_eq_zero.mpr (h n hn)

section Reflection
variable {H : LocalGroup.{g}} (ha : H.AbelianIndexTwo)
    (D : IndexTwo H.identity.toSubgroup) (hD : ∀ t, D.conjugation t = t⁻¹)
    {K : OpenSubgroup H.X} (hk : IsCompact (K : Set H.X)) (hle : K ≤ H.identity)
    (j : H.Irr.{g,r})

include ha hD in
theorem trace_average (t : H.identity.toSubgroup) :
    H.theta j (H.torusAverage K hk hle t).val = H.theta j (H.torusTest K hk hle t).val := by
  let ρ := (H.model j).representation
  have swap (s : H.identity.toSubgroup) : s.val * D.ε = D.ε * s.val⁻¹ := by
    have h := congrArg Subtype.val (hD s)
    change D.ε * s.val * D.ε = s.val⁻¹ at h
    rw [← h, ← mul_assoc, D.mul_self_assoc]
  let u : Module.End ℂ (space K j) := (ρ D.ε).restrict (by
    intro v hv s
    change ρ s.val (ρ D.ε v) = ρ D.ε v
    rw [← Module.End.mul_apply, ← map_mul, swap ⟨s.val,hle s.property⟩, map_mul,
      Module.End.mul_apply, show ρ s.val⁻¹ v = v from hv s⁻¹])
  have hu : u * u = 1 := by
    ext v
    change ρ D.ε (ρ D.ε v.val) = v.val
    rw [← Module.End.mul_apply, ← map_mul, D.mul_self, map_one, Module.End.one_apply]
  let r := action ha hle j
  have he : r t * u = u * r t⁻¹ := by
    ext v
    change ρ t.val (ρ D.ε v.val) = ρ D.ε (ρ t.val⁻¹ v.val)
    rw [← Module.End.mul_apply, ← map_mul, swap, map_mul, Module.End.mul_apply]
  have htr : LinearMap.trace ℂ _ (r t⁻¹) = LinearMap.trace ℂ _ (r t) := by
    calc
      _ = LinearMap.trace ℂ _ (u * (u * r t⁻¹)) := by rw [← mul_assoc, hu, one_mul]
      _ = _ := by rw [← he, LinearMap.trace_mul_comm, mul_assoc, hu, mul_one]
  change H.theta j ((2 : ℂ)⁻¹ • ((H.torusTest K hk hle t).val +
    (H.torusTest K hk hle t⁻¹).val)) = _
  rw [map_smul, map_add, torus_trace ha hle j hk, torus_trace ha hle j hk, htr, smul_eq_mul]
  ring
end Reflection

end BinaryTrace

namespace LocalSystem
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (e : ReciprocityCandidate F) (ψ : (binaryIndex F).Param)

theorem BinaryTransfer.ray (h : L.BinaryTransfer F e ψ) : L.BinaryRay F e ψ := by
  obtain ⟨R,A,hA,h⟩ := h
  refine ⟨R,A,1,hA,?_⟩
  intro J
  obtain ⟨K,hk,hle,hK,h⟩ := h J
  refine ⟨K,hk,hle,hK,fun w => ⟨0,fun n _ => ?_⟩⟩
  obtain ⟨f,hf,he⟩ := h (w * 1 ^ n)
  exact ⟨f,.inr hf,he⟩

open BinaryTrace

set_option maxHeartbeats 800000 in
theorem BinaryRay.traces
    (ha : ((L.table none).group ((binaryIndex F).key ψ)).AbelianIndexTwo)
    (D : IndexTwo ((L.table none).group ((binaryIndex F).key ψ)).identity.toSubgroup)
    (hD : ∀ t, D.conjugation t = t⁻¹) (h1 : (L.transfer none).ECR1 ((binaryIndex F).key ψ))
    (h : L.BinaryRay F e ψ) : L.BinaryTraces F e ψ := by
  let B := L.table none
  let x := (binaryIndex F).key ψ
  let H := B.group x
  obtain ⟨R,A,z,hA,h⟩ := h
  refine ⟨R,A,hA,?_⟩
  intro J
  obtain ⟨K,hk,hle,hK,h⟩ := h J
  refine ⟨K,hk,hle,hK,?_⟩
  let η : localWeilGroup F →* H.identity.toSubgroup :=
    R.identify.toMonoidHom.comp (R.chart.toMonoidHom.comp (reciprocityHom F e))
  let r : localWeilGroup F →* ComplexGL 2 :=
    A.val.comp ((MonoidHom.inl _ SL₂).comp (weilIn nonarchimedean _))
  let σ : Representation ℂ (localWeilGroup F) (ULift.{0} (Fin 2 → ℂ)) :=
    (wdCoordinates.{0} 2).toMonoidHom.comp ((Units.coeHom _).comp r)
  let c := (B.packet x).label
  let ρ := fun j => (action ha hle (c j)).comp η
  have tr (y : localWeilGroup F) : ∑ j, H.theta (c j) (H.torusTest K hk hle (η y)).val =
      ∑ j, LinearMap.trace ℂ _ (ρ j y) :=
    Finset.sum_congr rfl (fun j _ => torus_trace ha hle (c j) hk (η y))
  intro w
  obtain ⟨N,hw⟩ := h w
  refine (tr w).trans (recover_traces ρ σ w z N ?_)
  intro n hn
  obtain ⟨f,hf,he⟩ := hw n hn
  rw [← tr]
  have hs : (B.P x).sArthur = 0 := PacketTable.sArthur_eq_zero (L.presents none x)
    (binaryParameter F e ψ).1
  have aux (t : H.IdentityTest) (hm : ((L.transfer none).L x).matching
      ((L.transfer none).L x).principal f t) : ∑ j, H.theta (c j) t.val =
      LinearMap.trace ℂ _ (σ (w * z ^ n)) := by
    have hsum := B.S.distribution_shift (B.packet x) 0 t.val
    simp only [hs, zero_add, map_zero, AddChar.map_zero_eq_one, one_mul] at hsum
    rw [h1 f t hm] at he
    exact hsum.symm.trans he
  rcases hf with hf | hf
  · refine Eq.trans ?_ (aux (H.torusAverage K hk hle (η (w * z ^ n))) hf)
    exact Finset.sum_congr rfl (fun j _ => (trace_average ha D hD hk hle (c j) _).symm)
  · exact aux _ hf

theorem BinaryTraces.lines
    (ha : ((L.table none).group ((binaryIndex F).key ψ)).AbelianIndexTwo)
    (h : L.BinaryTraces F e ψ) : L.BinaryLines F e ψ := by
  let H := (L.table none).group ((binaryIndex F).key ψ)
  obtain ⟨R,A,hA,h⟩ := h
  let η : localWeilGroup F →* H.identity.toSubgroup :=
    R.identify.toMonoidHom.comp (R.chart.toMonoidHom.comp (reciprocityHom F e))
  let r : localWeilGroup F →* ComplexGL 2 :=
    A.val.comp ((MonoidHom.inl _ SL₂).comp (weilIn nonarchimedean _))
  let σ : Representation ℂ (localWeilGroup F) (ULift.{0} (Fin 2 → ℂ)) :=
    (wdCoordinates.{0} 2).toMonoidHom.comp ((Units.coeHom _).comp r)
  exact ⟨R,A,hA,line_of_trace ha ((L.table none).packet ((binaryIndex F).key ψ)).label η σ h⟩

theorem BinaryRay.abelian (h : L.BinaryRay F e ψ) :
    ((L.table none).group ((binaryIndex F).key ψ)).AbelianIndexTwo := by
  let x := (binaryIndex F).key ψ
  let H := (L.table none).group x
  let B := L.table none
  have ha : B.C.kind (B.P x).group = .evenO := by
    exact (B.kind _).trans (congrArg Index.kind (B.group_eq x))
  have hab : H.AbelianIndexTwo := by
    obtain ⟨R,-⟩ := h
    refine ⟨(B.components (B.P x).group ?_).trans (by rw [ha]; rfl), ?_⟩
    · exact lt_of_lt_of_eq (by decide : 0 < 2) (congrArg Index.degree (B.group_eq x)).symm
    · intro s t
      let q := R.chart.trans R.identify
      obtain ⟨z,rfl⟩ := q.surjective s
      obtain ⟨y,rfl⟩ := q.surjective t
      exact (map_mul q z y).symm.trans ((congrArg q (mul_comm z y)).trans (map_mul q y z))
  exact hab

end LocalSystem

theorem binaryRay : BinaryRayStatement.{u,v,w,i,g,r,o,a} := by
  intro p hp F L e ψ x H
  refine ⟨LocalSystem.BinaryTransfer.ray F L e ψ,?_⟩
  intro D hD h1 h
  have hab := LocalSystem.BinaryRay.abelian F L e ψ h
  have ht := LocalSystem.BinaryRay.traces F L e ψ hab D hD h1 h
  have hl := LocalSystem.BinaryTraces.lines F L e ψ hab ht
  exact ⟨ht,hl,binaryCharacters.2.2 F L e ψ hab hl⟩

end Langlands.Endoscopy.Classification
