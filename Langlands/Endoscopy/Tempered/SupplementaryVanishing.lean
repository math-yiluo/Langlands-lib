import Langlands.Endoscopy.Tempered.ComponentSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The supplementary vanishing argument at a place with nontrivial local R-group

The data and inputs of the argument by which Arthur, *The endoscopic classification
of representations*, Lemmas 5.4.3–5.4.4, and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, Propositions 6.4.4–6.4.5, show that
the elliptic signed sum of a global pair vanishes: the factorization of the
component terms at a place `v` (Arthur (4.2.4)–(4.2.5)), the expansions of the
local linear forms in the basis `T(G_v)` (Arthur (5.4.8)–(5.4.9), Mok
(6.4.17)–(6.4.18)), the resulting coefficient `d(τ_v, f^v)` of Arthur (5.4.10),
and the conclusion of Arthur, Corollary 3.5.3 (Mok, Proposition 4.3.9) for the
nonnegative spectral side; and the passage from these inputs to the vanishing of the
spectral side and of the elliptic signed sum (`SpectralSide.vanishing`). -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

universe s h v w t r p m j

/-- The local data at a place `v` attached to the global pair `(G, ψ)` of `C`:
decomposable functions `f = f_v f^v`, the factors of the component terms
`f_{v,G}(ψ_v, x_v)`, `f'_{v,G}(ψ_v, x_v)`, `f^v_G(ψ^v, x^v)`, `(f^v)'_G(ψ^v, x^v)`,
the basis `T(G_v)` with its linear forms `f_v ↦ f_{v,G}(τ_v)`, the local `R`-group
`R_{ψ_v}` with the image `x ↦ r_v(x)` of the global components, the local packet
`Π̃_{ψ_v}(M_v)` and the triples `(M_v, π_v, r)`, and the coefficients `a(π_v, x_v)`,
`a'(π_v, x_v)` of the expansions. -/
structure PlaceExpansion (C : ComponentTerms.{s,h}) where
  /-- The local test functions `H̃(G_v)`. -/
  Hv : Type v
  /-- The test functions away from `v`, `H̃(G(𝔸^v))`. -/
  Hw : Type w
  /-- The decomposable function `f = f_v f^v` in `H̃(G)`. -/
  prod : Hv → Hw → C.H
  /-- The local factor `f_v ↦ f_{v,G}(ψ_v, x_v)`. -/
  opv : C.S → Hv → ℂ
  /-- The local factor `f_v ↦ f'_{v,G}(ψ_v, x_v)`. -/
  endov : C.S → Hv → ℂ
  /-- The factor away from `v`, `f^v ↦ f^v_G(ψ^v, x^v)`. -/
  opw : C.S → Hw → ℂ
  /-- The factor away from `v`, `f^v ↦ (f^v)'_G(ψ^v, x^v)`. -/
  endow : C.S → Hw → ℂ
  /-- The basis `T(G_v)` of `W_0^{G_v}`-orbits of triples. -/
  T : Type t
  [decEqT : DecidableEq T]
  /-- The linear form `f_v ↦ f_{v,G}(τ_v)`. -/
  Θ : T → Hv → ℂ
  /-- The elements of `T(G_v)` represented by triples of the form `(M_v, σ_v, 1)`. -/
  trivialR : T → Prop
  /-- The local `R`-group `R_{ψ_v}`. -/
  R : Type r
  [groupR : Group R]
  /-- The image `x ↦ r_v(x)` of a global component in the local `R`-group. -/
  rv : C.S → R
  /-- The local packet `Π̃_{ψ_v}(M_v)` for the Levi subgroup `M_v` of `G_v`. -/
  Pi : Type p
  [fintypePi : Fintype Pi]
  /-- The class in `T(G_v)` of the triple `(M_v, π_v, r)`. -/
  triple : Pi → R → T
  /-- The coefficient `a(π_v, x_v)` of the expansion of `f_{v,G}(ψ_v, x_v)`. -/
  a : Pi → C.S → ℂ
  /-- The coefficient `a'(π_v, x_v)` of the expansion of `f'_{v,G}(ψ_v, x_v)`. -/
  a' : Pi → C.S → ℂ

attribute [instance] PlaceExpansion.decEqT PlaceExpansion.groupR PlaceExpansion.fintypePi

namespace PlaceExpansion

variable {C : ComponentTerms.{s,h}} (P : PlaceExpansion.{s,h,v,w,t,r,p} C)

/-- The factorization of the component terms of a decomposable function, Arthur
(4.2.4)–(4.2.5): `f_G(ψ, x) = f_{v,G}(ψ_v, x_v) f^v_G(ψ^v, x^v)` and
`f'_G(ψ, x) = f'_{v,G}(ψ_v, x_v) (f^v)'_G(ψ^v, x^v)`. -/
def Factorizes : Prop :=
  ∀ (x : C.S) (fv : P.Hv) (fw : P.Hw),
    C.op x (P.prod fv fw) = P.opv x fv * P.opw x fw ∧
      C.endo x (P.prod fv fw) = P.endov x fv * P.endow x fw

/-- The expansions of Arthur (5.4.8)–(5.4.9) in the basis `T(G_v)`:
`f_{v,G}(ψ_v, x_v) = ∑_{π_v} a(π_v, x_v) f_{v,G}(M_v, π_v, r_v(x))` and
`f'_{v,G}(ψ_v, x_v) = ∑_{π_v} a'(π_v, x_v) f_{v,G}(M_v, π_v, r_v(x))`. -/
def Expands : Prop :=
  ∀ (x : C.S) (fv : P.Hv),
    P.opv x fv = ∑ π, P.a π x * P.Θ (P.triple π (P.rv x)) fv ∧
      P.endov x fv = ∑ π, P.a' π x * P.Θ (P.triple π (P.rv x)) fv

/-- A triple `(M_v, π_v, r)` is of the form `(M_v, σ_v, 1)` only when `r = 1`. -/
def TrivialOnlyAtOne : Prop :=
  ∀ (π : P.Pi) (ρ : P.R), P.trivialR (P.triple π ρ) → ρ = 1

/-- The condition on the place `v` of Arthur (5.4.1)(c) and Mok (6.4.1)(c), for the
components in `E`: their images `r_v(x)` in the local `R`-group are nontrivial. -/
def Regular (E : Finset C.S) : Prop :=
  ∀ x ∈ E, P.rv x ≠ 1

/-- The support of the coefficient `d(τ_v, f^v)`: the classes of the triples
`(M_v, π_v, r_v(x))` for `π_v ∈ Π̃_{ψ_v}(M_v)` and `x ∈ E`. -/
def support (E : Finset C.S) : Finset P.T :=
  (Finset.univ ×ˢ E).image fun πx => P.triple πx.1 (P.rv πx.2)

/-- The coefficient `d(τ_v, f^v)` of Arthur (5.4.10), Mok (6.4.18):
`c ∑_x ∑_{π_v} (a'(π_v, x_v) (f^v)'_G(ψ^v, x^v) - a(π_v, x_v) f^v_G(ψ^v, x^v))` over
`x ∈ E` and `π_v` with `(M_v, π_v, r_v(x))` in the class `τ_v`. -/
def coeff (c : ℂ) (E : Finset C.S) (τ : P.T) (fw : P.Hw) : ℂ :=
  c * ∑ x ∈ E, ∑ π ∈ Finset.univ.filter (fun π => P.triple π (P.rv x) = τ),
    (P.a' π x * P.endow x fw - P.a π x * P.opw x fw)

/-- Arthur, the step after (5.4.10): under the condition (5.4.1)(c) on `E`, no triple
`(M_v, π_v, r_v(x))` with `x ∈ E` is of the form `(M_v, σ_v, 1)`, so the coefficient
`d(τ_v, f^v)` vanishes on such classes. -/
theorem coeff_eq_zero_of_trivialR (hT : P.TrivialOnlyAtOne) {E : Finset C.S}
    (hE : P.Regular E) (c : ℂ) {τ : P.T} (hτ : P.trivialR τ) (fw : P.Hw) :
    P.coeff c E τ fw = 0 := by
  unfold coeff
  rw [Finset.sum_eq_zero, mul_zero]
  intro x hx
  apply Finset.sum_eq_zero
  intro π hπ
  rw [Finset.mem_filter] at hπ
  rw [← hπ.2] at hτ
  exact absurd (hT π _ hτ) (hE x hx)

/-- Arthur (5.4.10), Mok (6.4.18): for a generic parameter, the factorization and the
expansions turn the elliptic signed sum of a decomposable function `f_v f^v` into
`∑_{τ_v} d(τ_v, f^v) f_{v,G}(τ_v)`, the sum running over the support of `d`. -/
theorem signedSum_prod_eq (hF : P.Factorizes) (hX : P.Expands) (hC : C.Generic)
    (c : ℂ) (E : Finset C.S) (fv : P.Hv) (fw : P.Hw) :
    c * C.signedSum E (P.prod fv fw) =
      ∑ τ ∈ P.support E, P.coeff c E τ fw * P.Θ τ fv := by
  rw [ComponentTerms.signedSum_of_generic hC]
  have hterm : ∀ x : C.S, C.endo x (P.prod fv fw) - C.op x (P.prod fv fw) =
      ∑ π, (P.a' π x * P.endow x fw - P.a π x * P.opw x fw) *
        P.Θ (P.triple π (P.rv x)) fv := by
    intro x
    rw [(hF x fv fw).1, (hF x fv fw).2, (hX x fv).1, (hX x fv).2,
      Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  simp only [hterm]
  unfold coeff
  simp only [Finset.mul_sum, Finset.sum_mul]
  have hmem : ∀ x ∈ E, ∀ π : P.Pi, P.triple π (P.rv x) ∈ P.support E := fun x hx π =>
    Finset.mem_image.2 ⟨(π, x), Finset.mem_product.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (hmem x hx π)]
  ring

end PlaceExpansion

/-- The spectral side of a global identity on compatible families
`F = {f^* ∈ H̃(G^*)}`: the function `f ∈ H̃(G)` of the family attached to `G`, and
finitely many pieces, each a linear combination with nonnegative coefficients of
irreducible characters (the terms `ι(N, G^*) tr R^{G^*}_{disc,ψ}(f^*)`, and, in the
companion case, the term (6.4.21) of Mok or its analogue in Arthur (5.2.12)). The
left side of the identity is their sum `lhs`. -/
structure SpectralSide (C : ComponentTerms.{s,h}) where
  /-- The compatible families. -/
  Fam : Type m
  /-- The function `f ∈ H̃(G)` of a family. -/
  member : Fam → C.H
  /-- The index set of the pieces. -/
  J : Type j
  [fintypeJ : Fintype J]
  /-- The pieces, as functions of the family. -/
  piece : J → Fam → ℂ

attribute [instance] SpectralSide.fintypeJ

namespace SpectralSide

variable {C : ComponentTerms.{s,h}} (L : SpectralSide.{s,h,m,j} C)

/-- The left side of the identity, the sum of the pieces. -/
def lhs (F : L.Fam) : ℂ :=
  ∑ i, L.piece i F

/-- Every `f ∈ H̃(G)` is the function attached to `G` by some compatible family. -/
def Embeds : Prop :=
  ∀ f : C.H, ∃ F : L.Fam, L.member F = f

/-- The conclusion of Arthur, Corollary 3.5.3 (Mok, Proposition 4.3.9) for the
spectral side `L` at the place `v` of `P`: whenever the left side equals, for every
family whose function attached to `G` is decomposable `f_v f^v`, a supplementary
expression `∑_{τ_v} d(τ_v, f^v) f_{v,G}(τ_v)` (Arthur (3.5.12)) over a finite set of
classes, with coefficients vanishing on classes of the form `(M_v, σ_v, 1)`, then
every piece of the left side and every coefficient vanish. -/
def SupplementaryVanishing (P : PlaceExpansion.{s,h,v,w,t,r,p} C) : Prop :=
  ∀ (U : Finset P.T) (d : P.T → P.Hw → ℂ),
    (∀ τ ∈ U, P.trivialR τ → ∀ fw, d τ fw = 0) →
    (∀ (F : L.Fam) (fv : P.Hv) (fw : P.Hw), L.member F = P.prod fv fw →
      L.lhs F = ∑ τ ∈ U, d τ fw * P.Θ τ fv) →
    (∀ i F, L.piece i F = 0) ∧ ∀ τ ∈ U, ∀ fw, d τ fw = 0

/-- The argument of Arthur, Lemma 5.4.3 (Mok, Proposition 6.4.4): if the left side of
the global identity is `c` times the elliptic signed sum over `E` (Arthur (5.2.2),
Mok (6.2.2)), with `c ≠ 0`, and the place `v` of `P` satisfies the hypotheses of the
supplementary vanishing, then every piece of the left side vanishes and the elliptic
signed sum vanishes on all of `H̃(G)`. -/
theorem vanishing {P : PlaceExpansion.{s,h,v,w,t,r,p} C} {c : ℂ} {E : Finset C.S}
    (hL : ∀ F, L.lhs F = c * C.signedSum E (L.member F)) (hc : c ≠ 0)
    (hEmb : L.Embeds) (hC : C.Generic) (hF : P.Factorizes) (hX : P.Expands)
    (hT : P.TrivialOnlyAtOne) (hE : P.Regular E) (hV : L.SupplementaryVanishing P) :
    (∀ i F, L.piece i F = 0) ∧ ∀ f, C.signedSum E f = 0 := by
  have hpiece := (hV (P.support E) (P.coeff c E)
    (fun τ _ hτ fw => P.coeff_eq_zero_of_trivialR hT hE c hτ fw)
    (fun F fv fw hFm => by
      rw [hL F, hFm, P.signedSum_prod_eq hF hX hC c E fv fw])).1
  refine ⟨hpiece, fun f => ?_⟩
  obtain ⟨F, rfl⟩ := hEmb f
  have h0 : L.lhs F = 0 := Finset.sum_eq_zero fun i _ => hpiece i F
  rw [hL F] at h0
  exact (mul_eq_zero.1 h0).resolve_left hc

end SpectralSide

end Langlands.Endoscopy.Tempered
