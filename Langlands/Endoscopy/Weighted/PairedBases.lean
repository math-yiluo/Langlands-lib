import Langlands.Endoscopy.Weighted.PairedChamber
import Langlands.Endoscopy.Weighted.InducedChamber
import Langlands.Endoscopy.Weighted.PairedInterval

/-! # Equivariant integral bases on paired Levi intervals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard RootInduction InducedDiagramProof

variable {A B D : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M H : LeviPair ρ}

namespace PairedChamber

theorem of_directions (h : LeviDirections ρ.first M.first)
    (h₁ : M.first ⊆ H.first) (h₂ : M.second ⊆ H.second) : Nonempty (PairedChamber M H) := by
  obtain ⟨⟨z, hz, hm⟩, y, hy, hr⟩ := h
  obtain ⟨C⟩ := CorootChamber.of_directions (levi_closed H.levi₁) h₁ z y hz hy (fun i _ => hm i) hr
  exact of_left C h₂

variable (C : PairedChamber M H)

theorem matching : ∃ (e : C.left.simple ≃ C.right.simple) (c : C.left.simple → ℚ),
    (∀ i, 0 < c i) ∧ ∀ i, C.left.vectors ψ.push i = c i • ratMap B.Y (C.right.vec (e i)) := by
  have hl := C.left.simpleRays ψ.push C.p C.pos₁
  rw [H.coroots] at hl
  exact hl.matching (C.right.simpleRays (LinearEquiv.refl ℚ B.YQ) C.p C.pos₂)

private theorem transport {J : Type} {σ τ : Γ →* Equiv.Perm J} {U W : Set J}
    (a : AdaptedCoroots A ρ.first M.first H.first σ U)
    (b : AdaptedCoroots B ρ.second M.second H.second τ W)
    (c : J → ℚ) (hp : ∀ i, 0 < c i)
    (hc : ∀ i, ψ.push (ratMap A.Y (a.vec i)) = c i • ratMap B.Y (b.vec i))
    (g : Γ) (i : J) : τ g i = σ g i ∧ c i = c (σ g i) := by
  have hind : LinearIndependent ℚ (fun j => ratMap B.Y (b.vec j)) :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ) b.independent
  have ha : (ρ.first g).coweightEquiv.symm.baseChange ℤ ℚ _ _ (ratMap A.Y (a.vec i)) =
      ratMap A.Y (a.vec (σ g i)) := congrArg (ratMap A.Y) (a.equivariant g i)
  have hb : (ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _ (ratMap B.Y (b.vec i)) =
      ratMap B.Y (b.vec (τ g i)) := congrArg (ratMap B.Y) (b.equivariant g i)
  have he := (ρ.compat g).2.2.2 (ratMap A.Y (a.vec i))
  rw [hc, map_smul, hb, ha, hc] at he
  have h := hind.eq_of_smul_apply_eq_smul_apply (c i) (c (σ g i)) (τ g i) (σ g i) (hp i).ne' he
  rw [h] at he
  exact ⟨h, hind.smul_left_injective _ he⟩

private theorem assemble {J : Type} [Fintype J] {σ τ : Γ →* Equiv.Perm J} {U W : Set J}
    (a : AdaptedCoroots A ρ.first M.first H.first σ U)
    (b : AdaptedCoroots B ρ.second M.second H.second τ W)
    (c : J → ℚ) (hp : ∀ i, 0 < c i)
    (hc : ∀ i, ψ.push (ratMap A.Y (a.vec i)) = c i • ratMap B.Y (b.vec i))
    (h : U = W) (hu : ∀ g i, σ g i ∈ U ↔ i ∈ U) : Nonempty (PairedCoroots M H) := by
  have ht : τ = σ := MonoidHom.ext fun g => Equiv.ext fun i => (transport a b c hp hc g i).1
  subst τ W
  refine ⟨⟨J, σ, U, ?_, a, b, c, hp, fun g i => (transport a b c hp hc g i).2.symm, hc⟩⟩
  intro g
  rw [Equiv.image_eq_preimage_symm]
  ext i
  simpa using (hu g ((σ g).symm i)).symm

include C in
theorem exists_bases : Nonempty (PairedCoroots M H) := by
  obtain ⟨e, c, hp, hc⟩ := C.matching
  let := Fintype.ofFinite C.left.simple
  let b := (Fintype.equivFin C.left.simple).symm
  refine assemble (C.left.adapted b) (C.right.adapted (b.trans e)) (c ∘ b)
    (fun i => hp (b i)) (fun i => hc (b i)) ?_ ?_
  · ext i
    change (b i).val.val ∈ M.first ↔ (e (b i)).val.val ∈ M.second
    rw [C.face₁, C.face₂, hc, map_smul, smul_eq_mul, mul_eq_zero_iff_left (hp _).ne']
  · intro g i
    change (b (b.symm (C.left.action g (b i)))).val.val ∈ M.first ↔ (b i).val.val ∈ M.first
    rw [b.apply_symm_apply]
    exact (levi_closed M.levi₁).stable g (b i).val.val

/-- Match and enumerate the two simple systems with one finite permutation action. -/
def bases : PairedCoroots M H := C.exists_bases.some

end PairedChamber

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]

namespace PairedInterval

/-- Build the integral comparison data on a monotone family from invariant
Levi directions on the first side alone. -/
def ofDirections (h : LeviDirections ρ.first M.first) (pair : ι → LeviPair ρ)
    (base : pair ⊥ = M) (mono₁ : Monotone fun L => (pair L).first)
    (mono₂ : Monotone fun L => (pair L).second) (full₁ : (pair ⊤).first = Set.univ)
    (full₂ : (pair ⊤).second = Set.univ) : PairedInterval M ι where
  pair := pair
  base := base
  mono₁ := mono₁
  mono₂ := mono₂
  full₁ := full₁
  full₂ := full₂
  bases L := by
    apply Nonempty.elim (PairedChamber.of_directions (H := pair L) h
      (by rw [← base]; exact mono₁ bot_le) (by rw [← base]; exact mono₂ bot_le))
    exact PairedChamber.exists_bases

omit [Finite Γ] in
private theorem restrict {τ : Γ →* D.datum.Aut} {S T : Set D.I} {h : IsLevi D τ S}
    (C : (trivial h).Cuts ι) (hl : ∀ L, IsLevi D τ (C.roots L))
    (c : CorootChamber τ S T) (ht : T = Set.univ) : C.Adapted := by
  subst T
  intro L R hr
  let d : CorootChamber τ S R.val := {
    closed := C.closed (hl L) hr
    subset := R.property
    f := c.f
    regular := fun i _ => c.regular i trivial
    positive := fun g i _ => c.positive g i trivial
    p := c.p
    nonneg := fun i _ => c.nonneg i trivial
    face := fun i _ => c.face i trivial }
  exact d.exists_adapted

/-- Restrict one matched ambient chamber to every admitted subsystem of
both intervals. -/
theorem adapted (I : PairedInterval M ι) (h : LeviDirections ρ.first M.first) :
    I.cuts₁.Adapted ∧ I.cuts₂.Adapted := by
  obtain ⟨C⟩ := PairedChamber.of_directions (H := I.pair ⊤) h (I.cuts₁.contains ⊤)
    (I.cuts₂.contains ⊤)
  exact ⟨restrict I.cuts₁ (fun L => (I.pair L).levi₁) C.left I.full₁,
    restrict I.cuts₂ (fun L => (I.pair L).levi₂) C.right I.full₂⟩

end PairedInterval
end Langlands.Endoscopy.Weighted
