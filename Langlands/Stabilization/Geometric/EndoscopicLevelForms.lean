import Langlands.Stabilization.Geometric.EndoscopicLevel
import Langlands.Stabilization.Geometric.GeometricExpansion
import Langlands.Stabilization.Geometric.UnramifiedEllipticExpansion

/-!
# The linear forms at an enlarged set of places in the proof of Proposition 10.3

J. Arthur, *A stable trace formula I. General expansions* (2002), §10, pp. 137–139. For a large
finite set `S ⊇ V`, the proof of Proposition 10.3 studies the linear forms
`I^E_orb(f) - I^E_ell(f, S)` and, for quasisplit `G`, `S^G_orb(f) - S^G_ell(f, S)` on tests `f`
on `V`. Here `I^E_ell(f, S) = I^E_ell(ḟ_S)` and `S^G_ell(f, S) = S^G_ell(ḟ_S)` with
`ḟ_S = f u^V_S` (STF I, §8, p. 109).

* By Lemma 7.2, (8.8) and (8.9), these forms expand as
  `Σ_γ (a^{G,E}(γ) - a^{G,E}_ell(γ, S)) f_G(γ)` and `Σ_δ (b^G(δ) - b^G_ell(δ, S)) f^E_G(δ)`;
  likewise, with (8.5), `I_orb(f) - I_ell(f, S) = Σ_γ (a^G(γ) - a^G_ell(γ, S)) f_G(γ)`.
* By the definitions (7.5), (7.6) on `V` and on `S`, and Corollary 8.2, the difference (10.12)
  `(I^E_orb(f) - I^E_ell(f, S)) - ε(G) (S^G_orb(f) - S^G_ell(f, S))` equals
  `Σ_{G' ∈ E^0_ell(G,V)} ι(G, G') (Ŝ'_orb(f') - Ŝ'_ell(f', S))` (top of p. 139).
* For quasisplit `G`, the endoscopic and invariant forms coincide.

`LevelFormsStatement` states these facts for one enlargement `Y` of the coefficient case on `V`
and one test `u` on `G^V_S`, with abstract coefficients `c` for the forms `Ŝ'_ell(f', S)`.
`AuxiliaryPairingStatement` identifies `c` with the coefficients (8.7) of the auxiliary groups
`G̃'` enlarged to `S` (`AuxiliaryEnlargement`), by Corollary 8.2 and (8.9) for `G̃'`.
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace CoefficientFamilies

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    (C : CoefficientFamilies.{u,v,w,r} D)

/-- The stable linear form `g ↦ Σ_{δ'} c(δ') g^{G̃'}(δ')` on the auxiliary group of the proper
term `e`, for coefficients `c` on the stable basis elements of the auxiliary groups. With
`c = C.lower k` it is `C.lowerForm k e`. -/
def auxiliaryForm (c : C.proper.Pair → ℂ) (e : C.proper.reps.Index)
    (g : (C.proper.aux e).tests.space) : ℂ :=
  ∑ᶠ d, c ⟨e, d⟩ * (C.proper.aux e).basis.endoscopic d.val g

end CoefficientFamilies

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S)

/-- The auxiliary group `G̃'` of the proper term `e` on `V`, enlarged to `S` and identified with
the auxiliary group of the proper term `e'` on `S`.

* `T`, `D`: tests and bases for `G̃'` on `S`, with the central character of the auxiliary group
  of `e`.
* `P`, `I`, `unit`: the products `δ'ℓ'` of the basis of `e` on `V` with the bounded elements
  `ℓ' ∈ L^E(G̃'^V_S)` and the unit `u'^V_S` (STF I, §8).
* `transport`: the stable elements of `D` correspond to the stable elements of the auxiliary
  basis of `e'`. -/
structure AuxiliaryEnlargement (e : A.C.proper.reps.Index) (e' : Y.C.proper.reps.Index) where
  T : GeometricTests (A.C.proper.aux e).character S
  D : DistributionBasis (A.C.proper.aux e).character S T
  P : GlobalCentralTorus.UnramifiedProduct (A.C.proper.aux e).basis D
  I : P.Indexed
  unit : P.tests
  transport : ↥D.Δ ≃ ↥(Y.C.proper.aux e').basis.Δ

namespace AuxiliaryEnlargement

variable {Y} {e : A.C.proper.reps.Index} {e' : Y.C.proper.reps.Index}
    (Q : Y.AuxiliaryEnlargement e e')

open Classical in
/-- The stable elliptic coefficient `b^{G̃'}_ell(δ'')` on `S` of the proper term `e'`, carried
to the basis `Q.D` and extended by zero off its stable elements. -/
def lowerCoeff (x : Q.D.ΔE) : ℂ :=
  if h : x ∈ Q.D.Δ then Y.C.lower .elliptic ⟨e', Q.transport ⟨x, h⟩⟩ else 0

/-- The coefficient (8.7) for the auxiliary group:
`b^{G̃'}_ell(δ', S) = Σ_{ℓ' ∈ L(G̃'^V_S)} b^{G̃'}_ell(δ'ℓ') r^{G̃'}(ℓ')`, at a stable basis element
`δ'` of the proper term `e` on `V`. -/
def coefficient (d : ↥(A.C.proper.aux e).basis.Δ) : ℂ :=
  ∑ᶠ l ∈ Q.I.stableClasses, Q.lowerCoeff (Q.I.productE d.val l) *
    Q.I.stableUnramifiedOrbital Q.unit l

end AuxiliaryEnlargement

end CoefficientCase.Enlargement

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) (u : Y.P.tests)

/-- The form `I_orb(f) - I_ell(f, S)`, with `I_ell(f, S) = I_ell(ḟ_S)` and `ḟ_S = f ⊗ u`. -/
def invariantGap (f : A.T.space) : ℂ :=
  A.C.invariantForm .orbital f - Y.C.invariantForm .elliptic (Y.P.tensor f u)

/-- The form `I^E_orb(f) - I^E_ell(f, S)`, with `I^E_ell(f, S) = I^E_ell(ḟ_S)`. -/
def endoscopicGap (f : A.T.space) : ℂ :=
  A.C.endoscopicForm .orbital f - Y.C.endoscopicForm .elliptic (Y.P.tensor f u)

/-- The form `S^G_orb(f) - S^G_ell(f, S)` for quasisplit `G`, with
`S^G_ell(f, S) = S^G_ell(ḟ_S)`. -/
def stableGap (h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space) : ℂ :=
  A.C.residualForm .orbital h f - Y.C.residualForm .elliptic h (Y.P.tensor f u)

/-- The conditions on `ḟ_S = f ⊗ u` under which the elliptic expansions on `S` regroup into
(8.5), (8.8) and (8.9) (`EllipticExpansionRegroupingStatement`): every orbital class in
`Γ^E_ell(G,S,ζ)` that meets the support of `ḟ_S` is a product class, and `ḟ_S` vanishes at the
nonorbital elements of `Γ^E_ell(G,S,ζ)` and at the elements of `Δ^E_ell(G,S,ζ)` that are not
products. -/
def ProductCoverage (f : A.T.space) : Prop :=
  (∀ c' : A.ζ.OrbitalClass S, Y.D.orbital c' ∈ Y.C.ΓEell →
      ¬ Disjoint (Y.T.support (Y.P.tensor f u)) c'.val → ∃ c k, c' = Y.P.productClass c k) ∧
  (∀ e' ∈ Y.C.ΓEell, e' ∉ Set.range Y.D.orbital → (∀ e k, Y.I.product e k ≠ e') →
      Y.D.invariant e' (Y.P.tensor f u) = 0) ∧
  ∀ d' ∈ Y.C.ΔEell, (∀ d l, Y.I.productE d l ≠ d') → Y.D.endoscopic d' (Y.P.tensor f u) = 0

/-- The comparison of the proper terms on `V` with those on `S` given by Corollary 8.2.
`σ` sends the elliptic endoscopic data of `G` unramified outside `V` to the same data among
those unramified outside `S`, with the same coefficients `ι(G, G')`; `c` gives the coefficients
`b^{G̃'}_ell(δ', S)` of the form `Ŝ'_ell(f', S)`. For the test `g e` on `V` and the test `gS e'`
on `S`, the stable elliptic form of `σ e` at `gS (σ e)` is `Ŝ'_ell(g e, S)`, and the stable
elliptic forms of the data outside the image of `σ` vanish at their tests. -/
def AuxiliaryPairing (g : ∀ e, (A.C.proper.aux e).tests.space)
    (gS : ∀ e, (Y.C.proper.aux e).tests.space)
    (σ : A.C.proper.reps.Index → Y.C.proper.reps.Index) (c : A.C.proper.Pair → ℂ) : Prop :=
  Function.Injective σ ∧
  (∀ e, (Y.C.proper.aux (σ e)).weight = (A.C.proper.aux e).weight) ∧
  (∀ e, Y.C.lowerForm .elliptic (σ e) (gS (σ e)) = A.C.auxiliaryForm c e (g e)) ∧
  ∀ e', e' ∉ Set.range σ → Y.C.lowerForm .elliptic e' (gS e') = 0

end CoefficientCase.Enlargement

open Classical in
/-- The opening of the proof of Proposition 10.3 of STF I (pp. 137–139) at one enlargement `Y`
of the coefficient case `A` on `V` to a finite set `S`, and one test `u` on `G^V_S`.

1. For quasisplit `G`, `I^E_orb(f) - I^E_ell(f, S) = I_orb(f) - I_ell(f, S)`.
2. Suppose the support conditions `FormSupport` hold for the orbital coefficients on `V` and the
   elliptic coefficients on `S`, and `EllipticInputs` holds on `S`. Let `E` and `L` contain the
   supports of the orbital coefficients on `V` (`Covers`) and the basis elements `γ`, `δ` with
   `γk ∈ Γ^E_ell(G,S,ζ)`, `δℓ ∈ Δ^E_ell(G,S,ζ)` for some `k`, `ℓ`. If `ḟ_S = f ⊗ u` satisfies
   `ProductCoverage`, then (Lemma 7.2, (8.5), (8.8), (8.9))
   `I_orb(f) - I_ell(f, S) = Σ_{γ ∈ E} (a^G(γ) - a^G_ell(γ, S)) f_G(γ)`,
   `I^E_orb(f) - I^E_ell(f, S) = Σ_{γ ∈ E} (a^{G,E}(γ) - a^{G,E}_ell(γ, S)) f_G(γ)` and, for
   quasisplit `G`, `S^G_orb(f) - S^G_ell(f, S) = Σ_{δ ∈ L} (b^G(δ) - b^G_ell(δ, S)) f^E_G(δ)`,
   where `a^G_ell(γ, S)`, `a^{G,E}_ell(γ, S)` and `b^G_ell(δ, S)` are (8.4), (8.6) and (8.7)
   for `u`.
3. Suppose further that the proper transfers on `V` and on `S` satisfy `Matches`, that `g e`
   are transfers of `f` and `gS e'` transfers of `ḟ_S`, and that they are related by
   `AuxiliaryPairing` with coefficients `c`. Then (10.12):
   `(I^E_orb(f) - I^E_ell(f, S)) - ε(G) (S^G_orb(f) - S^G_ell(f, S)) =
     Σ_e ι(G, G'_e) (Ŝ'_orb(g e) - Ŝ'_ell(g e, S))`,
   with `ε(G) = 1` for quasisplit `G` and `0` otherwise, `Ŝ'_orb = C.lowerForm .orbital e` and
   `Ŝ'_ell(·, S) = C.auxiliaryForm c e`. -/
def LevelFormsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (u : Y.P.tests),
    (∀ (_h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space),
      Y.endoscopicGap u f = Y.invariantGap u f) ∧
    (A.C.FormSupport .orbital → Y.C.FormSupport .elliptic →
      (Y.C.EllipticInputs → ∀ (E : Set A.D.Γ) (L : Set A.D.ΔE), A.C.Covers .orbital E L →
        Y.I.ellipticPreimage Y.C ⊆ E → Y.I.stablePreimage Y.C ⊆ L →
        ∀ f : A.T.space, Y.ProductCoverage u f →
          Y.invariantGap u f =
            ∑ᶠ γ ∈ E, (A.C.a γ - Y.I.aEllS Y.C u γ) * A.D.invariant γ f ∧
          Y.endoscopicGap u f =
            ∑ᶠ γ ∈ E, (A.C.aEnd γ - Y.I.aEndEllS Y.C u γ) * A.D.invariant γ f ∧
          ∀ h : A.G.toMultipleGroup.IsQuasiSplit, Y.stableGap u h f =
            ∑ᶠ δ ∈ L, (A.C.b h δ - Y.I.bEllS Y.C h u δ) * A.D.endoscopic δ f) ∧
      (A.C.proper.Matches → Y.C.proper.Matches →
        ∀ (f : A.T.space) (g : ∀ e, (A.C.proper.aux e).tests.space)
          (gS : ∀ e, (Y.C.proper.aux e).tests.space)
          (σ : A.C.proper.reps.Index → Y.C.proper.reps.Index) (c : A.C.proper.Pair → ℂ),
          (∀ e, (A.C.proper.aux e).Match f (g e)) →
          (∀ e, (Y.C.proper.aux e).Match (Y.P.tensor f u) (gS e)) →
          Y.AuxiliaryPairing g gS σ c →
          Y.endoscopicGap u f -
              (if h : A.G.toMultipleGroup.IsQuasiSplit then Y.stableGap u h f else 0) =
            ∑ᶠ e, ((A.C.proper.aux e).weight : ℂ) *
              (A.C.lowerForm .orbital e (g e) - A.C.auxiliaryForm c e (g e))))

/-- The pairing of the proper terms on `V` and on `S` in the proof of Proposition 10.3 of STF I
(p. 138), from Corollary 8.2 and (8.9) for the auxiliary groups.

Let `σ` send the proper terms on `V` injectively to proper terms on `S` with the same weights
`ι(G, G')`, and let `Q e` enlarge the auxiliary group of `e` to `S`. Let `g e` be tests on the
auxiliary groups on `V` and `gS e'` transfers of `ḟ_S = f ⊗ u` on `S`, and suppose that

* (Corollary 8.2, `V ⊇ V_ram(G̃')`) for each `e`, the stable basis values on `S` of
  `(g e) ⊗ u'^V_S` are the values of `ḟ_S` at the images of the corresponding stable elements of
  the auxiliary basis of `σ e`;
* (the product condition of Corollary 8.2) every stable basis element on `S` of the auxiliary
  group of `e` is a product `δ'ℓ'` of a stable `δ'` on `V` with `ℓ' ∈ L(G̃'^V_S)`, or else
  `(g e) ⊗ u'^V_S` vanishes there;
* (Corollary 8.2, `V ⊉ V_ram(G̃')`) for every proper term `e'` on `S` outside the image of `σ`,
  `ḟ_S` vanishes at the images of the stable elements of its auxiliary basis.

If the elliptic coefficients on `S` satisfy `FormSupport` and the proper transfers on `S`
satisfy `Matches`, then `AuxiliaryPairing` holds with the coefficients
`c(e, δ') = b^{G̃'}_ell(δ', S)` of (8.7) for the auxiliary groups (`Q e`.`coefficient`), formed
from the stable elliptic coefficients of the proper terms on `S`. In particular the stable
elliptic form of `σ e` at `gS (σ e)` is `Σ_{δ'} b^{G̃'}_ell(δ', S) (g e)^{G̃'}(δ')`, the
regrouping (8.9) on the auxiliary group. -/
def AuxiliaryPairingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S)
    (u : Y.P.tests),
    Y.C.FormSupport .elliptic → Y.C.proper.Matches →
    ∀ (f : A.T.space) (g : ∀ e, (A.C.proper.aux e).tests.space)
      (gS : ∀ e, (Y.C.proper.aux e).tests.space)
      (σ : A.C.proper.reps.Index → Y.C.proper.reps.Index)
      (Q : ∀ e, Y.AuxiliaryEnlargement e (σ e)),
      (∀ e, (Y.C.proper.aux e).Match (Y.P.tensor f u) (gS e)) →
      Function.Injective σ →
      (∀ e, (Y.C.proper.aux (σ e)).weight = (A.C.proper.aux e).weight) →
      (∀ e (x : ↥(Q e).D.Δ), (Q e).D.endoscopic x.val ((Q e).P.tensor (g e) (Q e).unit) =
        ((Y.C.proper.aux (σ e)).image ((Q e).transport x)).elim 0
          fun d => Y.D.endoscopic d (Y.P.tensor f u)) →
      (∀ e, ∀ x ∈ (Q e).D.Δ,
        (∃ d ∈ (A.C.proper.aux e).basis.Δ, ∃ l ∈ (Q e).I.stableClasses,
          (Q e).I.productE d l = x) ∨
        (Q e).D.endoscopic x ((Q e).P.tensor (g e) (Q e).unit) = 0) →
      (∀ e', e' ∉ Set.range σ → ∀ x : ↥(Y.C.proper.aux e').basis.Δ,
        ((Y.C.proper.aux e').image x).elim 0 (fun d => Y.D.endoscopic d (Y.P.tensor f u)) = 0) →
      Y.AuxiliaryPairing g gS σ fun x => (Q x.1).coefficient x.2

/-- The opening of the proof of Proposition 10.3 at one enlargement: `LevelFormsStatement` and
`AuxiliaryPairingStatement`. -/
def EndoscopicLevelFormsStatement : Prop :=
  LevelFormsStatement.{u,v,w,r} ∧ AuxiliaryPairingStatement.{u,v,w,r}

end Langlands.Stabilization.Geometric
