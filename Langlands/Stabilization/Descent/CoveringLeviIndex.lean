import Langlands.Endoscopy.LocalDuality.Components

/-! # The Levi lattice index in the covering comparison of MW VII.4.4 -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.LocalDuality

universe u v w

section Lattices

variable {Γ : Type u} [Group Γ] {P Q : Type v} [AddCommGroup P] [AddCommGroup Q]

/-- For the character module `P` of a dual centre `Z(Ĝ)`, the invariant integral
functionals on `P`. This is the lattice `X^*(G)^{Γ}`, since `X^*(G) = Hom(P, ℤ)`. -/
def invariantCharacters (ρ : Representation ℤ Γ P) : Submodule ℤ (Module.Dual ℤ P) where
  carrier := {χ | ∀ (g : Γ) (x : P), χ (ρ g x) = χ x}
  add_mem' {χ ψ} hχ hψ g x := by
    simp only [LinearMap.add_apply, hχ g x, hψ g x]
  zero_mem' _ _ := rfl
  smul_mem' n χ hχ g x := by
    simp only [LinearMap.smul_apply, hχ g x]

/-- The lattice `A_{G,ℤ} = Hom(X^*(G)^{Γ}, ℤ)`. -/
abbrev centreLattice (ρ : Representation ℤ Γ P) :=
  Module.Dual ℤ (invariantCharacters ρ)

/-- Composition with an equivariant map `f : P → Q` of character modules, from the
invariant functionals on `Q` to those on `P`. -/
def characterPullback (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (f : P →ₗ[ℤ] Q) (hf : ∀ (g : Γ) (x : P), f (ρ g x) = τ g (f x)) :
    invariantCharacters τ →ₗ[ℤ] invariantCharacters ρ where
  toFun χ := ⟨χ.val ∘ₗ f, fun g x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, hf g x, χ.property g (f x)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For a restriction `r : P_M → P_G` from the character module of `Z(M̂)` to that of
`Z(Ĝ) ⊂ Z(M̂)`, the lattice `A^G_{M,ℤ}`: the kernel of `A_{M,ℤ} → A_{G,ℤ}`. -/
def relativeLattice (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (r : P →ₗ[ℤ] Q) (hr : ∀ (g : Γ) (x : P), r (ρ g x) = τ g (r x)) :
    Submodule ℤ (centreLattice ρ) :=
  LinearMap.ker (characterPullback ρ τ r hr).dualMap

end Lattices

/-- MW VII.4.4 (10)–(11) together with the count of components that precedes (8), in
the character modules `P_G, P_M, Q_G, Q_M` of `Z(Ĝ), Z(M̂), Z(Ĝ♭), Z(M̂♭)`. The
restrictions `r` and `s` correspond to the inclusions `Z(Ĝ) ⊂ Z(M̂)` and
`Z(Ĝ♭) ⊂ Z(M̂♭)`, the maps `cG` and `cM` to the dual maps `Ẑ(G) → Ẑ(G♭)` and
`Ẑ(M) → Ẑ(M♭)`. The kernel of `r` has a basis permuted by `Γ`, and `cM` identifies
the kernels of `s` and `r`. Then `cM` carries `A^{G♭}_{M♭,ℤ}` injectively into
`A^G_{M,ℤ}`, with index `|π₀(Z(Ĝ)^Γ)| |π₀(Z(M̂♭)^Γ)| / (|π₀(Z(M̂)^Γ)| |π₀(Z(Ĝ♭)^Γ)|)`. -/
def CoveringLeviIndexStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {PG PM QG QM : Type v}
    [AddCommGroup PG] [AddCommGroup PM] [AddCommGroup QG] [AddCommGroup QM]
    [Module.Finite ℤ PG] [Module.Finite ℤ PM] [Module.Finite ℤ QG] [Module.Finite ℤ QM]
    (ρG : Representation ℤ Γ PG) (ρM : Representation ℤ Γ PM)
    (σG : Representation ℤ Γ QG) (σM : Representation ℤ Γ QM),
    ρM.ker.FiniteIndex →
    ∀ (r : PM →ₗ[ℤ] PG) (hr : ∀ (g : Γ) (x : PM), r (ρM g x) = ρG g (r x))
      (s : QM →ₗ[ℤ] QG) (hs : ∀ (g : Γ) (x : QM), s (σM g x) = σG g (s x))
      (cG : QG →ₗ[ℤ] PG) (_hcG : ∀ (g : Γ) (x : QG), cG (σG g x) = ρG g (cG x))
      (cM : QM →ₗ[ℤ] PM) (hcM : ∀ (g : Γ) (x : QM), cM (σM g x) = ρM g (cM x))
      {ι : Type w} [Fintype ι] (act : Γ →* Equiv.Perm ι) (k : (ι → ℤ) →ₗ[ℤ] PM),
    Function.Surjective r → Function.Surjective s →
    Function.Injective cM → r ∘ₗ cM = cG ∘ₗ s →
    (LinearMap.ker s).map cM = LinearMap.ker r →
    Function.Injective k → LinearMap.range k = LinearMap.ker r →
    (∀ (g : Γ) (f : ι → ℤ), k (fun i => f ((act g).symm i)) = ρM g (k f)) →
    let c := (characterPullback σM ρM cM hcM).dualMap
    let Λ := relativeLattice ρM ρG r hr
    let Λb := relativeLattice σM σG s hs
    Λb.map c ≤ Λ ∧ Set.InjOn c Λb ∧
      (Λb.map c).toAddSubgroup.relIndex Λ.toAddSubgroup *
          Nat.card (Components ρM) * Nat.card (Components σG) =
        Nat.card (Components ρG) * Nat.card (Components σM)

end Langlands.Stabilization.Descent
