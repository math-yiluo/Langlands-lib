import Langlands.Endoscopy.CoTempered.StarOrdinaryTransfer

/-! # Ordinary transfer on each rank from tensor matching -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z b a
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

namespace StarOrdinaryTransfer
variable {U : Type t} {P : ECR.Parameter.{u,v,w,i} C}

private theorem project_rank {I : Type*} (s : I ↪ U) (v : I →₀ ℂ) :
    Finsupp.lcomapDomain (R := ℂ) s s.injective (includeRank s v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single p c =>
    rw [includeRank, Finsupp.linearCombination_single, map_smul, Finsupp.lcomapDomain_apply,
      Finsupp.comapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]

private theorem expand {H : C.G} {n : ℕ} {f : S.Test H} {k : Fin n → S.Test H}
    {c : Fin n → ℂ} (h : ∀ π, S.theta H π f = ∑ j, c j * S.theta H π (k j)) (v : S.Irr H →₀ ℂ) :
    S.realize H v f = ∑ j, c j * S.realize H v (k j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
  | single p d =>
    simp only [S.realize_single, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]

variable {X Y : Type t} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℂ (U →₀ ℂ)}
    {A₀ : StarTransferTests.{t,t,t,b} F G J} {l : X} {m : Y} {v : U →₀ ℂ}

private theorem Graded.rank {H : C.G} {s : S.Irr H ↪ U}
    (h : Graded A₀ (S := S) s l m) (he : ∀ j, A₀.eval j v = A₀.pair j l m) :
    v = includeRank s (Finsupp.lcomapDomain (R := ℂ) s s.injective v) := by
  apply sub_eq_zero.mp
  apply A₀.separates
  intro j
  rw [map_sub, sub_eq_zero]
  rcases h j with ⟨f,hf⟩ | ⟨hz,hp⟩
  · rw [hf, test]
    simp only [LinearMap.comp_apply, project_rank]
  · rw [he, hp, hz]

private theorem Matched.formula {s : S.Irr P.group ↪ U} {x : A P.I}
    {D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P (x + P.sArthur)}
    {L : PacketAt.{u,v,w,i,g,r,o} S P} (h : Matched A₀ x D s l m)
    (he : ∀ j, A₀.eval j v = A₀.pair j l m) (hr : ECR2Statement L D)
    (f : S.Test P.group) (hf : S.Support P (x + P.sArthur) f) :
    S.realize P.group (Finsupp.lcomapDomain (R := ℂ) s s.injective v) f =
      (↑(C.kind P.group).index : ℂ) * S.distribution P L (x + P.sArthur) f := by
  obtain ⟨n,c,q,k,u,hk,hu⟩ := h f hf
  have hw (f : S.Test P.group) :
      (↑(C.kind P.group).index : ℂ) * S.distribution P L (x + P.sArthur) f =
      S.realize P.group (L.packetVector (P.family.centralRelations.mkQ x)) f := by
    rw [S.distribution_shift, ← S.weightedValue_single L, S.weightedValue_eq]
    rfl
  rw [hw, expand (S := S) hk, expand (S := S) hk (L.packetVector _)]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hu j
  have hh := he (q j)
  rw [h₃, h₄, hr _ h₁ _ h₂, hw] at hh
  exact congrArg (c j * ·) hh

private theorem Other.vanish {s : S.Irr P.group ↪ U} {x : A P.I}
    (h : Other A₀ (S := S) (P := P) x s l m) (he : ∀ j, A₀.eval j v = A₀.pair j l m)
    (hO : C.kind P.group = .evenO) (f : S.Test P.group) (hf : S.OnComponent (P.family.det x + 1) f) :
    S.realize P.group (Finsupp.lcomapDomain (R := ℂ) s s.injective v) f = 0 := by
  obtain ⟨n,c,q,hq,hz⟩ := h hO f hf
  change test S s f v = 0
  simp only [hq, he, hz, mul_zero, Finset.sum_const_zero]

end StarOrdinaryTransfer

theorem starOrdinaryTransfer : StarOrdinaryTransferStatement.{u,v,w,i,g,r,o,t,z,b,a} := by
  intro ht C S P Q L M U F s d copies x y n m A₀ D E hn hm hD hE l₀ r₀ l₁ r₁ hg ho hs ha
  obtain ⟨T,hT,he⟩ := ht A₀
  exact ⟨{
    negative := hn
    positive := hm
    transfer := T
    compatible := hT
    value := Finsupp.lcomapDomain s s.injective (T l₀ r₀)
    source := hg.rank (he l₀ r₀)
    tests := ⟨hs.formula (he l₀ r₀) hD, ho.vanish (he l₀ r₀)⟩
    target := ha.formula (he l₁ r₁) hE }⟩

end Langlands.Endoscopy.CoTempered
