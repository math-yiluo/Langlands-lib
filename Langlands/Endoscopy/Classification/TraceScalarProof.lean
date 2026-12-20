import Langlands.Endoscopy.Classification.TraceScalar
import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Endoscopy.Classification.LocalIntertwiningProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Character.FiniteFamilyProof

/-! # Proof of the scalar relation from the distributional one at a multiplicity-free packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis

universe u v w i g r o a

namespace TraceScalarProof

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {J : Type*} [Fintype J] {U : J → Type*} [∀ j, AddCommGroup (U j)]
  [∀ j, Module ℂ (U j)] {τ : ∀ j, Representation ℂ G (U j)}

/-- When the summands are irreducible, admissible and pairwise inequivalent, every
intertwining map from a summand into the sum is a multiple of its inclusion. -/
theorem eq_smul_inc (S : Summands ρ τ) (hτ : ∀ j, IsAdmissible (τ j))
    (hirr : ∀ j, (τ j).IsIrreducible)
    (hne : Pairwise fun j k => ¬ Nonempty ((τ j).Equiv (τ k)))
    (j : J) (ι : (τ j).IntertwiningMap ρ) : ∃ μ : ℂ, ∀ y, ι y = μ • S.inc j y := by
  obtain ⟨μ, hμ, -⟩ :=
    admissibleSchur_scalarEndomorphism (τ j) (hτ j) (hirr j) ((S.proj j).comp ι)
  refine ⟨μ, fun y => ?_⟩
  rw [← S.total (ι y), Finset.sum_eq_single j]
  · have h := congrArg (fun F : (τ j).IntertwiningMap (τ j) => F y) hμ
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.id_apply] at h
    rw [h, map_smul]
  · intro k _ hk
    have h0 := ((admissibleSchur (G := G)) (τ j) (hτ j) (hirr j)).2.1 (τ k) (hτ k) (hirr k)
      |>.2 (hne (Ne.symm hk)) ((S.proj k).comp ι)
    have h := congrArg (fun F : (τ j).IntertwiningMap (τ k) => F y) h0
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] at h
    rw [h, map_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Under the same hypotheses an intertwining self-map of the sum acts on every
copy of a summand by one scalar. -/
theorem exists_scalar (S : Summands ρ τ) (hτ : ∀ j, IsAdmissible (τ j))
    (hirr : ∀ j, (τ j).IsIrreducible)
    (hne : Pairwise fun j k => ¬ Nonempty ((τ j).Equiv (τ k)))
    (T : ρ.IntertwiningMap ρ) (j : J) :
    ∃ c : ℂ, ∀ (ι : (τ j).IntertwiningMap ρ) y, T (ι y) = c • ι y := by
  obtain ⟨c, hc⟩ := eq_smul_inc S hτ hirr hne j (T.comp (S.inc j))
  refine ⟨c, fun ι y => ?_⟩
  obtain ⟨μ, hμ⟩ := eq_smul_inc S hτ hirr hne j ι
  have hcy := hc y
  simp only [Representation.IntertwiningMap.comp_apply] at hcy
  rw [hμ, map_smul, hcy, smul_comm]

/-- The model of an irreducible class is irreducible. -/
theorem model_isIrreducible (L : LocalGroup.{g}) (σ : LocalGroup.Irr.{g,r} L) :
    (L.model σ).IsIrreducible :=
  σ.val.exists_eq.choose_spec.choose

/-- Classes with equivalent models are equal. -/
theorem eq_of_equiv (L : LocalGroup.{g}) (σ τ : LocalGroup.Irr.{g,r} L)
    (h : Nonempty ((L.model σ).representation.Equiv (L.model τ).representation)) : σ = τ := by
  obtain ⟨e⟩ := h
  apply Subtype.ext
  obtain ⟨hσ, hσ'⟩ := σ.val.exists_eq.choose_spec
  obtain ⟨hτ, hτ'⟩ := τ.val.exists_eq.choose_spec
  rw [← hσ', ← hτ']
  exact SmoothRep.irreducibleIsoClass_eq_of_equiv hσ hτ e

section Packet

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} {p : B.Presentation x} (N : p.Counts)

/-- At a multiplicity-free packet, distinct marked summands carry distinct labels. -/
theorem label_injective (hMF : (B.packet x).MultiplicityFree) :
    Function.Injective (fun k : N.Occ => N.label ((B.packet p.residual).label k.1) k.2) := by
  intro k l hkl
  apply N.matchOcc.injective
  apply hMF
  rw [N.preserves, N.preserves]
  exact hkl

/-- The self-map acts by one scalar on every copy of a marked summand. -/
theorem summand_scalar (S : R.Splitting p N) (hMF : (B.packet x).MultiplicityFree)
    (u : p.Word) (k : N.Occ) : ∃ c : ℂ,
      ∀ (ι : ((B.group x).model
          (N.label ((B.packet p.residual).label k.1) k.2)).representation.IntertwiningMap
          (R.ind p ((B.packet p.residual).toSupport k.1))) y,
        R.selfMap p u ((B.packet p.residual).toSupport k.1) (ι y) = c • ι y := by
  refine exists_scalar (S ((B.packet p.residual).toSupport k.1))
    (fun b => (N.label _ b).property) (fun b => model_isIrreducible _ _) ?_
    (R.selfMap p u ((B.packet p.residual).toSupport k.1)) k.2
  intro b b' hbb' he
  apply hbb'
  have h : (⟨k.1, b⟩ : N.Occ) = ⟨k.1, b'⟩ :=
    label_injective N hMF (eq_of_equiv _ _ _ he)
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The trace sum when the self-map acts on each marked summand by a scalar. -/
theorem traceSum_eq_sum (S : R.Splitting p N) (u : p.Word) (c : N.Occ → ℂ)
    (hc : ∀ (k : N.Occ) y,
      R.selfMap p u ((B.packet p.residual).toSupport k.1)
          ((S ((B.packet p.residual).toSupport k.1)).inc k.2 y) =
        c k • (S ((B.packet p.residual).toSupport k.1)).inc k.2 y)
    (f : B.S.Test (B.P x).group) :
    R.traceSum p u f = ∑ k : N.Occ, c k *
      B.S.theta (B.P x).group (N.label ((B.packet p.residual).label k.1) k.2) f := by
  rw [Fintype.sum_sigma]
  unfold PacketTable.Transfers.Operators.traceSum
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Summands.trace_scalar (B.group x) (S ((B.packet p.residual).toSupport j))
    (R.adm p ((B.packet p.residual).toSupport j))
    (fun b => (N.label _ b).property)
    (R.selfMap p u ((B.packet p.residual).toSupport j)).toLinearMap
    (fun b => c ⟨j, b⟩) (fun b y => hc ⟨j, b⟩ y) f

/-- The packet character sum reindexed by the marked summands. -/
theorem characters_eq_sum (u : p.Word) (f : B.S.Test (B.P x).group) :
    (∑ j : (B.packet x).Occ,
      B.sign x j (p.component u) * B.S.theta (B.P x).group ((B.packet x).label j) f) =
    ∑ k : N.Occ, B.sign x (N.matchOcc k) (p.component u) *
      B.S.theta (B.P x).group (N.label ((B.packet p.residual).label k.1) k.2) f := by
  rw [← Equiv.sum_comp N.matchOcc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [N.preserves]

/-- Linear independence of the characters of the marked summands. -/
theorem coeff_eq_zero (hReg : (B.group x).haar.Regular) (hMF : (B.packet x).MultiplicityFree)
    (g : N.Occ → ℂ)
    (h : ∀ f : B.S.Test (B.P x).group, ∑ k : N.Occ, g k *
      B.S.theta (B.P x).group (N.label ((B.packet p.residual).label k.1) k.2) f = 0)
    (k : N.Occ) : g k = 0 := by
  classical
  let e := Fintype.equivFin N.Occ
  let A : Fin (Fintype.card N.Occ) → SmoothRep.{0,g,r} ℂ (B.group x).X := fun n =>
    (B.group x).model (N.label ((B.packet p.residual).label (e.symm n).1) (e.symm n).2)
  have hAadm : ∀ n, (A n).IsAdmissible := fun n => (N.label _ (e.symm n).2).property
  have hAirr : ∀ n, (A n).IsIrreducible := fun n => model_isIrreducible _ _
  have hAne : Pairwise fun n m =>
      ¬ Nonempty ((A n).representation.Equiv (A m).representation) := by
    intro n m hnm he
    exact hnm (e.symm.injective (label_injective N hMF (eq_of_equiv _ _ _ he)))
  have hli := Character.finiteFamilyLinearIndependence (B.group x).X (B.group x).haar _ A
    hAadm hAirr hAne
  rw [Fintype.linearIndependent_iff] at hli
  have hk := hli (fun n => g (e.symm n)) ?_ (e k)
  · simpa only [Equiv.symm_apply_apply] using hk
  · apply LinearMap.ext
    intro f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    exact (Equiv.sum_comp e.symm (fun k : N.Occ => g k *
      B.S.theta (B.P x).group (N.label ((B.packet p.residual).label k.1) k.2) f)).trans (h f)

/-- The scalars of a trace decomposition are the signs of the packet. -/
theorem scalar_eq_sign (hReg : (B.group x).haar.Regular) (hE : D.ECR2 x) (hA : R.ALIR x)
    (hMF : (B.packet x).MultiplicityFree) (S : R.Splitting p N) (u : p.Word)
    (c : N.Occ → ℂ)
    (hc : ∀ (k : N.Occ) y,
      R.selfMap p u ((B.packet p.residual).toSupport k.1)
          ((S ((B.packet p.residual).toSupport k.1)).inc k.2 y) =
        c k • (S ((B.packet p.residual).toSupport k.1)).inc k.2 y)
    (k : N.Occ) : c k = B.sign x (N.matchOcc k) (p.component u) := by
  have hchar := ((localIntertwining R x hE).2.mp hA).2 p u
  have hz := coeff_eq_zero N hReg hMF
    (fun k => B.sign x (N.matchOcc k) (p.component u) - c k) (fun f => by
      have h1 : (∑ j : (B.packet x).Occ, B.sign x j (p.component u) *
          B.S.theta (B.P x).group ((B.packet x).label j) f) = R.traceSum p u f := hchar f
      rw [characters_eq_sum N u f, traceSum_eq_sum R N S u c hc f] at h1
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h1) k
  exact (sub_eq_zero.mp hz).symm

/-- The scalar relation from scalars equal to the signs. -/
theorem acts_of_scalars (c : p.Word → N.Occ → ℂ)
    (hc : ∀ (u : p.Word) (k : N.Occ)
      (ι : ((B.group x).model
          (N.label ((B.packet p.residual).label k.1) k.2)).representation.IntertwiningMap
          (R.ind p ((B.packet p.residual).toSupport k.1))) y,
        R.selfMap p u ((B.packet p.residual).toSupport k.1) (ι y) = c u k • ι y)
    (key : ∀ (u : p.Word) (k : N.Occ), c u k = B.sign x (N.matchOcc k) (p.component u)) :
    R.Acts p N := by
  intro u k C ι y
  exact (hc u k ι y).trans (congrArg (· • ι y) (key u k))

/-- The scalar relation on every marked summand of one presentation. -/
theorem acts (hReg : (B.group x).haar.Regular) (hE : D.ECR2 x) (hA : R.ALIR x)
    (hMF : (B.packet x).MultiplicityFree) (S : R.Splitting p N) : R.Acts p N := by
  choose c hc using summand_scalar R N S hMF
  exact acts_of_scalars R N c hc fun u k =>
    scalar_eq_sign R N hReg hE hA hMF S u (c u) (fun k y => hc u k _ y) k

end Packet

end TraceScalarProof

open TraceScalarProof in
/-- AGIKMS Lemma 1.10.2, passage from (A-LIR) to (LIR), at a multiplicity-free packet. -/
theorem traceScalar : TraceScalarStatement.{u,v,w,i,g,r,o,a} :=
  fun R _ hReg hE hA hMF _ N ⟨S⟩ => acts R N hReg hE hA hMF S

end Langlands.Endoscopy.Classification
