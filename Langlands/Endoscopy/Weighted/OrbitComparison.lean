import Langlands.Endoscopy.Weighted.ExtendedCharacter
import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.Endoscopy.Weighted.LieOrbitFactor
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbits

/-! # Comparison on a fixed matching stable class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality

variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
  [CommGroup A] [MulDistribMulAction Γ A]
  {U V H J X' : Type*} [CommGroup U] [CommGroup V] [Group H] [Group J]
  [MulDistribMulAction Γ H] [MulAction Γ X'] {C : TorusComplex Γ U V}
  {B' : TwistedSpace J X'} {π : H →* J}

/-- The map from the simply connected cover of the descended centralizer
into the ambient simply connected group, in common torus coordinates. -/
structure OrbitEmbedding (d : LieOrbitFactor S x A) (T : PinnedTorus C B' π) where
  incl : S →* H
  equivariant : ∀ (σ : Γ) g, incl (σ • g) = σ • incl g
  j : KernelTorusMap A C
  restrict : ∀ a : isotropy S x, T.sc (j.incl (d.e a)) = incl a.val

open LieOrbitFactor

/-- A choice of geometric lifts of the rational adjoint action. Multiplication
is preserved modulo the geometric center. -/
structure RationalLifts (Γ S R : Type*) [Group Γ] [Group S] [MulDistribMulAction Γ S]
    [Group R] where
  lift : R → adjointLifts Γ S
  central : ∀ a b, ((lift a * lift b).val)⁻¹ * (lift (a * b)).val ∈ Subgroup.center S

namespace RationalLifts
variable {R : Type*} [Group R] (l : RationalLifts Γ S R) (d : LieOrbitFactor S x A)
  (hc : Subgroup.center S ≤ isotropy S x)

/-- Character for the right conjugation convention in the refined sum. -/
def weight (hc : Subgroup.center S ≤ isotropy S x) : R →* ℂˣ :=
  MonoidHom.mk' (fun a => (d.adjointCharacter hc (l.lift a))⁻¹) (by
    intro a b
    rw [d.adjointCharacter_eq hc _ _ (l.central a b), map_mul, mul_inv_rev, mul_comm])

theorem weight_eq (a : R) :
    l.weight d hc a = d.adjointCharacter hc (l.lift a⁻¹) := by
  have he : l.weight d hc a⁻¹ = (d.adjointCharacter hc (l.lift a⁻¹))⁻¹ := rfl
  rw [map_inv] at he
  exact inv_injective he

theorem factor_inverse {Y₀ : Type*} [MulAction R Y₀] (f : Y₀ → Y)
    (ha : ∀ a y, f (a • y) = (l.lift a).val • f y) (a : R) (y : Y₀) :
    d.factor (f (a⁻¹ • y)) = (l.weight d hc a : ℂ) * d.factor (f y) := by
  rw [ha, d.factor_adjoint hc, l.weight_eq]

end RationalLifts

namespace OrbitEmbedding
variable {d : LieOrbitFactor S x A} {T : PinnedTorus C B' π} (i : OrbitEmbedding d T)

def cocycle (d : LieOrbitFactor S x A) (g : Transporter S x) : Cocycle Γ A :=
  mapCocycle d.e.toMonoidHom d.he (transporterCocycle S x g)

theorem locallyConstant (d : LieOrbitFactor S x A) (g : Transporter S x) :
    IsLocallyConstant (cocycle d g).val := by
  have h : IsLocallyConstant (transporterCocycle S x g).val :=
    IsLocallyConstant.desc _ Subtype.val ((d.h g.val).comp (fun a => g.val⁻¹ * a)) Subtype.val_injective
  exact h.comp d.e

theorem class_eq (d : LieOrbitFactor S x A) (g : Transporter S x) :
    lcClass (cocycle d g) (locallyConstant d g) = d.classOf g := rfl

theorem embedded (g : Transporter S x) (σ : Γ) :
    T.sc (i.j.incl ((cocycle d g).val σ)) = (i.incl g.val)⁻¹ * σ • i.incl g.val := by
  change T.sc (i.j.incl (d.e ((transporterCocycle S x g).val σ))) = _
  rw [i.restrict]
  change i.incl (g.val⁻¹ * σ • g.val) = _
  rw [map_mul, map_inv, i.equivariant]

variable {W U' V' L M G X G₁ X₁ : Type*} [Group W] [CommGroup U'] [CommGroup V']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [Group G] [Group G₁] {B : TwistedSpace G X} {B₁ : TwistedSpace G₁ X₁}
  {D : TorusComplex W U' V'} {ρ : L →* M}
  {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ k, Field (E k)]
  (P : TorusComplex.Pairing C D) (Z : WeilTorus D ρ)
  (r : ∀ k, RootFactor (E k)) (ν : ∀ k, E k) (hreg : ∀ k, (r k).Regular (ν k))
  (lam₁ : ExtensionData B₁) (lamZ : ExtensionData B)

/-- Ratio at the base point of a fixed stable class. -/
def scalar (d : LieOrbitFactor S x A) (T : PinnedTorus C B' π) (δ : X₁) (γ : X) : ℂˣ :=
  mwAbsoluteAt P T Z r ν hreg lam₁ lamZ δ γ / d.base

/-- The ratio at a transported point is independent of the transporter.
Only the group character of the left multiplier is needed. -/
theorem compare (hc : i.j.character P Z.cycle = d.χ) (δ : X₁) (γ : X)
    (g : Transporter S x) {T' : PinnedTorus C B' π} (ht : T.Transport T' (i.incl g.val))
    (u : G) (hu : lamZ.χ u = 1) :
    mwAbsoluteAt P T' Z r ν hreg lam₁ lamZ δ (B.left u γ) =
      scalar P Z r ν hreg lam₁ lamZ d T δ γ * d.value g := by
  rw [mwAbsoluteAt, lamZ.value_left, hu, one_mul,
    mwAbsolute_transport P T Z r ν hreg _ _ ht i.j (cocycle d g) (locallyConstant d g) (i.embedded g),
    class_eq, hc, scalar, mwAbsoluteAt, LieOrbitFactor.value, ← mul_assoc, div_mul_cancel]

/-- Use the Lie character obtained from a fixed dual element. Adjointness
and the image of `s` supply the character identity in `compare`. -/
theorem compare_dual [TopologicalSpace W] {N : Type*} [CommGroup N]
    {a : W →* MulAut N} {F : Subgroup N} (h : ∀ b, (∀ w, a w b = b) → b ∈ F)
    (β : F →* LocallyConstantH1 Γ A →* ℂˣ) (q : V' →* N)
    (he : ∀ σ v, q (D.act₁ σ v) = a σ (q v)) (hd : ∀ u, q (D.d u) = 1)
    (hn : TorusComplex.Natural i.j.classMap (TorusComplex.projection D a q he hd)
      (ClassPairing.pairing h β) P)
    (s : F) (hs : s.val = q Z.s) (hχ : d.χ = β s)
    (δ : X₁) (γ : X) (g : Transporter S x) {T' : PinnedTorus C B' π}
    (ht : T.Transport T' (i.incl g.val)) (u : G) (hu : lamZ.χ u = 1) :
    mwAbsoluteAt P T' Z r ν hreg lam₁ lamZ δ (B.left u γ) =
      scalar P Z r ν hreg lam₁ lamZ d T δ γ * d.value g :=
  i.compare P Z r ν hreg lam₁ lamZ
    ((ClassPairing.restrict h β i.j P q he hd hn Z.cycle s hs).trans hχ.symm) δ γ g ht u hu

theorem scalar_one (d : LieOrbitFactor S x A) (T : PinnedTorus C B' π)
    {δ : X₁} {γ : X} (hδ : δ ∈ lam₁.coset) (hγ : γ ∈ lamZ.coset)
    (hbase : d.base = 1) (hadapt : mwAbsolute P T Z r ν hreg 1 1 = 1) :
    scalar P Z r ν hreg lam₁ lamZ d T δ γ = 1 := by
  rw [scalar, mwAbsoluteAt_cosets P T Z r ν hreg lam₁ lamZ hδ hγ, hadapt, hbase, div_one]

variable {R S₀ V₀ Y₀ I : Type*} [Group R] [Group S₀] [MulAction R V₀] [MulAction R Y₀]

/-- Pointwise comparison with the same refinement representative as in
the Lie integral. The character is computed on geometric adjoint lifts. -/
theorem compare_refinement (hc : i.j.character P Z.cycle = d.χ)
    (δ : X₁) (γ : X) (l : RationalLifts Γ S R) (hz : Subgroup.center S ≤ isotropy S x)
    (f : Y₀ → Y) (ha : ∀ a y, f (a • y) = (l.lift a).val • f y)
    (π₀ : S₀ →* R) (pr : V₀ → Y₀) (X₀ : I → V₀) (c : Σ k, SCOrbitIndex π₀ (X₀ k))
    (g : Transporter S x) (hg : f (pr (X₀ c.1)) = g.val • x.val)
    {T' : PinnedTorus C B' π} (ht : T.Transport T' (i.incl g.val)) (u : G) (hu : lamZ.χ u = 1) :
    (mwAbsoluteAt P T' Z r ν hreg lam₁ lamZ δ (B.left u γ) : ℂ) *
        (l.weight d hz (scOrbitTransporter π₀ (X₀ c.1) c.2) : ℂ) =
      (scalar P Z r ν hreg lam₁ lamZ d T δ γ : ℂ) * d.factor (f (scOrbitPoint π₀ pr X₀ c)) := by
  rw [i.compare P Z r ν hreg lam₁ lamZ hc δ γ g ht u hu, scOrbitPoint,
    l.factor_inverse d hz f ha, hg, d.factor_smul, Units.val_mul]
  ac_rfl

end OrbitEmbedding
end Langlands.Endoscopy.Weighted
