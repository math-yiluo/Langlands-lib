import Langlands.Endoscopy.CoTempered.JacquetOccurrence
import Langlands.Endoscopy.CoTempered.JacquetRecovery

/-! # Excluding a higher first singleton on the removal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR.NegativeExtraction ECR.NegativePacking
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l h f q j z

/-- A realization of an ordered induction with first factor at length `e`.
The remaining GL representation need only have finite length. -/
structure JacquetLeading {U : Type j} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (a : U) (e : ℕ)
    (X : StarMember.{g,r,i,o}) (I : SmoothRep.{0,g,z} ℂ X.group.X) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{f} p
  P : F.TopologicalData
  ρ : P.CuspidalDatum.{max f q,f}
  x : ℝ
  off : ℤ
  offset : 2 * (x + (off : ℝ)) + (e : ℝ) = 1
  G : ℕ → LocalGroup.{f}
  [ng : ∀ n, NonarchimedeanGroup (G n).X]
  line : Line F P ρ x G U
  n : ℕ
  D : GLObject.{f,q} F P n
  finite : letI := P.topology; D.HasFiniteLength
  π : GroupObject.{f,q} G (ρ.rank+n)
  start : π.IsIrreducible
  source : line.name _ (irreducibleIsoClass π start) = a
  reads : line.Reads (ρ.rank+n) N (· = e)
  large : (G (ρ.rank+n)).X ≃ₜ* X.group.X
  first : π.representation.Equiv (X.rep.representation.comp large.toMonoidHom)
  full : letI := P.topology
    Representation.Equiv (I.representation.comp large.toMonoidHom)
      (line.induce _ ((P.binaryNormalizedProductFunctor ρ.rank n).obj
        ((cuspRep F P ρ x off).obj,D))).representation

/-- A nonzero map to the induction detects a coefficient of the first Jacquet operator. -/
theorem JacquetLeading.detect {U : Type j} {N : ℕ → Module.End ℕ (U →₀ ℕ)} {a : U} {e : ℕ}
    {X : StarMember.{g,r,i,o}} {I : SmoothRep.{0,g,z} ℂ X.group.X}
    (M : JacquetLeading.{g,r,i,o,f,q,j,z} N a e X I) (he : 2 ≤ e)
    (occ : Occurs (X.packet.label X.occ) I) : N e (Finsupp.single a 1) ≠ 0 := by
  let _ := M.prime
  let _ := M.ng
  let _ := M.P.topology
  obtain ⟨b,hb⟩ := occ
  let _ : X.rep.representation.IsIrreducible := (X.packet.label X.occ).val.exists_eq.choose_spec.choose
  have hi := (Representation.IsIrreducible.injective_or_eq_zero b).resolve_right hb
  have emb : IsSubrepresentation M.π (M.line.induce _
      ((M.P.binaryNormalizedProductFunctor M.ρ.rank M.n).obj
        ((cuspRep M.F M.P M.ρ M.x M.off).obj,M.D))) :=
    ⟨ofHom (M.full.toIntertwiningMap.comp ((pullbackMap M.large b).comp M.first.toIntertwiningMap)),
      M.full.injective.comp (hi.comp M.first.injective)⟩
  obtain ⟨Y,hY,_,hit⟩ := M.reads.step (e := e) rfl he M.offset le_rfl M.D M.finite M.π M.start emb
  rw [M.source] at hit
  intro hz
  exact hit (DFunLike.congr_fun hz _)

namespace JacquetOccurrence
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

/-- At each higher length inside the chain the opposite signs for adjacent
blocks persist under the overlap correction. -/
theorem inside (crit : T.system.Criterion) {e : ℕ} (lo : C.d < e) (hi : e ≤ C.t)
    (par : e % 2 = C.d % 2) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) :
    T.jac C.ρ e (Finsupp.single D.occ.code 1) = 0 := by
  have hd := C.hd
  have mem := C.mem e lo.le hi par
  have old := C.mem (e-2) (by omega) (by omega) (by omega)
  have present : (C.ρ,e) ∈ TableOcc.param T.L D.occ := D.param.symm ▸ mem
  have prev : (C.ρ,e-2) ∈ TableOcc.param T.L D.occ := D.param.symm ▸ old
  have he : 2 ≤ e := by omega
  obtain ⟨top⟩ := T.top D.occ C.ρ e he present
  have van : T.system.deriv C.ρ e D.occ = none := by
    refine (crit.deriv_eq_none_iff _ _ _ he present).mpr (.inl ⟨by omega,prev,?_⟩)
    intro eq
    change TableOcc.gen T.L D.occ C.ρ e = TableOcc.gen T.L D.occ C.ρ (e-2) at eq
    have h := C.signs e lo hi par
    have same : correction c.X.φ₀ C.ρ (e-2) = correction c.X.φ₀ C.ρ e := by
      simp only [correction, show Even (e-2) ↔ Even e by simp only [Nat.even_iff]; omega]
    rw [D.values c.lengthParity _ _ mem, D.values c.lengthParity _ _ old, same, ← eq] at h
    have hz : correction c.X.φ₀ C.ρ e * TableOcc.gen T.L D.occ C.ρ e = 0 := by
      linear_combination h / 2
    have unit : correction c.X.φ₀ C.ρ e ≠ 0 := by unfold correction; split <;> simp
    have sq : TableOcc.gen T.L D.occ C.ρ e ^ 2 = 1 := crit.gen_sq _ _ _ present
    rw [(mul_eq_zero.mp hz).resolve_left unit] at sq
    norm_num at sq
  have vanish := top.none_iff.mp van
  change (T.jac C.ρ e ^ (TableOcc.param T.L D.occ).count (C.ρ,e)) (Finsupp.single D.occ.code 1) = 0 at vanish
  rwa [D.param, C.single e lo hi par, pow_one] at vanish

variable (L : JacquetRun T C.ρ)

/-- Vanishing on the negative side at every strictly higher length of the same parity. -/
theorem higher (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (missing : ∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param T.L D.occ →
      T.jac C.ρ e (Finsupp.single D.occ.code 1) = 0)
    {e : ℕ} (lo : C.d < e) (par : e % 2 = C.d % 2) :
    L.N e (Finsupp.single c.inducingClass 1) = 0 := by
  have he := C.hd.trans lo.le
  have van : T.jac C.ρ e (Finsupp.single D.occ.code 1) = 0 := by
    rcases le_or_gt e C.t with hi | hi
    · exact inside (C := C) crit lo hi par D
    · exact missing e he (by rw [D.param]; exact C.absent _ hi par)
  have ex := (L.commute e he).symm.power_zero_iff 1 D.occ.code
  rw [pow_one, pow_one, inducing L act] at ex
  exact ex.mp van

/-- Exclude all leading higher singletons for the packing argument. Models
are needed only on nonzero induction spaces. -/
theorem maximal (crit : T.system.Criterion) (act : JacquetHead.Action D.dual L.U)
    (missing : ∀ e, 2 ≤ e → (C.ρ,e) ∉ TableOcc.param T.L D.occ →
      T.jac C.ρ e (Finsupp.single D.occ.code 1) = 0)
    (A : Family.{g,z} c.X.D.inducing.group)
    (model : ∀ i t, Nontrivial (A 0 ((i+1,i+1) :: t)) →
      Nonempty (JacquetLeading.{g,r,_,o,f,q,_,z} L.N c.inducingClass (C.d+2*(i+1))
        c.X.D.inducing (A 0 ((i+1,i+1) :: t)))) :
    ∀ i t, ¬ Occurs (c.X.D.inducing.packet.label c.X.D.inducing.occ) (A 0 ((i+1,i+1) :: t)) := by
  intro i t occ
  have nt : Nontrivial (A 0 ((i+1,i+1) :: t)) := by
    by_contra! hs
    obtain ⟨b,hb⟩ := occ
    exact hb (by ext; exact Subsingleton.elim _ _)
  obtain ⟨M⟩ := model i t nt
  have := C.hd
  exact M.detect (by omega) occ (higher L crit act missing (by omega) (by omega))

end JacquetOccurrence
end Langlands.Endoscopy.CoTempered
