import Langlands.Endoscopy.LieKernel.Comparison

/-! # The regular Fourier kernel and its measures -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

section General
variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- The rational Lie centralizer. For regular semisimple `x` this is a Cartan subalgebra. -/
def Cartan (x : Space G) : Submodule F (Space G) :=
  LinearMap.ker (LieModule.toEnd F (Space G) (Space G) x)

/-- The stabilizer of a regular point realizes the rational points of its maximal torus. -/
abbrev torus (x : Space G) := stabilizer (rationalPoints G) x

/-- Index of the torus in its rational normalizer. -/
def weylOrder (x : Space G) : ℕ :=
  Nat.card (LeftQuotient ((torus G x).subgroupOf (Subgroup.normalizer (torus G x : Set _))))

/-- Conjugation by `g` identifies the two centralizers as subgroups. -/
def SendsTorus (x y : Space G) (g : rationalPoints G) : Prop :=
  ∀ t, t ∈ torus G x ↔ g * t * g⁻¹ ∈ torus G y

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom]

/-- One regular point for each rational conjugacy class of regular centralizers. -/
structure Cartans where
  n : ℕ
  point : Fin n → Space G
  regular : ∀ i, Regular G (point i)
  covers : ∀ x, Regular G x → ∃ i g, SendsTorus G (point i) x g
  unique : ∀ i j g, SendsTorus G (point i) (point j) g → i = j

/-- The torus measure depends only on the subgroup and transports by conjugation. -/
def CoherentMeasures (dg : Ambient G) (m : Measures G dg) : Prop :=
  ∀ x y (hx : Regular G x) (hy : Regular G y) (g : rationalPoints G), SendsTorus G x y g →
    (m x hx).dh.map (fun t => g * t.val * g⁻¹) = (m y hy).dh.map Subtype.val

/-- Local comparison with group Haar measure through the exponential graph. -/
def AmbientExponential (dX : Measure (Space G)) (dg : Measure (rationalPoints G)) : Prop :=
  ∃ U : Set (Space G), IsOpen U ∧ 0 ∈ U ∧
    (∀ V ∈ U, ∃! g, IsLieExponential G V g) ∧
    ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      dX W = dg {g | ∃ V ∈ W, IsLieExponential G V g}

/-- Local comparison on the centralizer, with the same graph and neighborhoods
as in nonstandard transfer. -/
def CartanExponential (x : Space G) (dV : Measure (Cartan G x))
    (dt : Measure (torus G x)) : Prop :=
  ∃ U : Set (Cartan G x), IsOpen U ∧ 0 ∈ U ∧
    (∀ V ∈ U, ∃! t : torus G x, IsLieExponential G V.val t.val) ∧
    ∀ W ⊆ U, IsOpen W → 0 ∈ W →
      dV W = dt {t | ∃ V ∈ W, IsLieExponential G V.val t.val}

variable {G} {ψ : UnitaryAdditiveCharacter F}
namespace Kernel
variable (P : Kernel G ψ)

/-- The self-dual additive measure for the restricted pairing. -/
def dZ (x : Space G) : Measure (Cartan G x) :=
  selfDualMeasure (fun v w : Cartan G x => ψ.complex (P.pairing.form v.val w.val))

/-- The two group measures at the identity in units of self-dual additive measures. -/
structure Normalization where
  a : ℝ
  b : Space G → ℝ
  positive : 0 < a
  ambient : AmbientExponential G (ENNReal.ofReal a • P.dx) P.dg.val
  toralPositive : ∀ x, Regular G x → 0 < b x
  toral : ∀ x (hx : Regular G x),
    CartanExponential G x (ENNReal.ofReal (b x) • P.dZ x) (P.measures x hx).dh

/-- The ambient density relative to the self-dual measure. -/
def density (N : P.Normalization) (x z : Space G) : ℂ :=
  (↑(N.a / N.b z / lieDiscriminantFactor F z) : ℂ) * P.iHat x z

/-- The Weyl sum with absolutely integrable summands on each Cartan. -/
def WeylSum (C : Cartans G) (φ : Space G → ℂ) (value : ℂ) : Prop :=
  (∀ i, Integrable (fun z : Cartan G (C.point i) => φ z.val) (P.dZ (C.point i))) ∧
    value = ∑ i, (weylOrder G (C.point i) : ℂ)⁻¹ *
      ∫ z : Cartan G (C.point i), φ z.val ∂P.dZ (C.point i)

/-- Ordinary Weyl integration for the given quotient measures. -/
def WeylIntegration : Prop :=
  ∀ (N : P.Normalization) (C : Cartans G) (f : SchwartzBruhat (Space G)),
    P.WeylSum C (fun z => (↑(N.b z / N.a * lieDiscriminantFactor F z) : ℂ) * P.J z f)
      (∫ z, f.val z ∂P.dx)

/-- The orbital integral defining `J` converges absolutely. -/
def Converges : Prop :=
  ∀ x (hx : Regular G x) (f : SchwartzBruhat (Space G)),
    Integrable (ActionOrbital.orbitFunction (rationalPoints G) x f.val) (P.measures x hx).ν

/-- The ambient integral represents the Fourier transform of each regular orbital integral. -/
def Represents : Prop :=
  ∀ (N : P.Normalization) x, Regular G x → ∀ f : SchwartzBruhat (Space G),
    Integrable (fun z => f.val z * P.density N x z) P.dx ∧
    P.J x (P.hat f) = ∫ z, f.val z * P.density N x z ∂P.dx

/-- The integral formula with self-dual Cartan measures, for every transversal. -/
def Expansion : Prop :=
  ∀ (C : Cartans G) x, Regular G x → ∀ f : SchwartzBruhat (Space G),
    P.WeylSum C (fun z => P.J z f * P.iHat x z) (P.J x (P.hat f))

/-- Analytic characterization of the normalized kernel, with pointwise values on
the regular locus and zero extension elsewhere. -/
structure IsKernel : Prop where
  reductive : IsConnectedReductive G
  coherent : CoherentMeasures G P.dg P.measures
  cartans : Nonempty (Cartans G)
  weyl : ∀ x, Regular G x → 0 < weylOrder G x
  haar : ∀ x, Regular G x → (P.dZ x).IsAddHaarMeasure
  normalization : Nonempty P.Normalization
  converges : P.Converges
  integration : P.WeylIntegration
  zero : ∀ x z, (¬ Regular G x ∨ ¬ Regular G z) → P.iHat x z = 0
  locallyConstant : ∀ x z, Regular G x → Regular G z →
    ∀ᶠ p : Space G × Space G in 𝓝 (x, z), P.iHat p.1 p.2 = P.iHat x z
  invariant : ∀ (g h : rationalPoints G) x z, P.iHat (g • x) (h • z) = P.iHat x z
  represents : P.Represents
  expansion : P.Expansion
end Kernel

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  [LocallyOfFiniteType H.X.hom]

/-- The specified Cartan identification preserves the forms and transports the
Lie measures corresponding under exponentiation to the two torus measures. -/
def CompatibleAt (P : Kernel G ψ) (Q : Kernel H ψ) (x : Space G) (y : Space H)
    (e : Cartan G x ≃ₗ[F] Cartan H y) : Prop :=
  (∀ v w, Q.pairing.form (e v).val (e w).val = P.pairing.form v.val w.val) ∧
    ∃ (hx : Regular G x) (hy : Regular H y) (dV : Measure (Cartan G x)),
      dV.IsAddHaarMeasure ∧ CartanExponential G x dV (P.measures x hx).dh ∧
      CartanExponential H y (dV.map e) (Q.measures y hy).dh
end General

section Nonstandard
open Nonstandard
variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K]
  {A B : DiagramPinned F K} {ψ : UnitaryAdditiveCharacter F}

/-- Compatibility for the centralizer maps of the triple at all matched regular points. -/
def NonstandardCompatible (T : LeviTriple A B) (P : Kernel A.group ψ) (Q : Kernel B.group ψ) : Prop :=
  P.IsKernel ∧ Q.IsKernel ∧
  ∀ X, ToralRegular X → ∀ x ∈ stableToralClass A.pin X,
    ∀ y ∈ stableToralClass B.pin (T.lieMap X),
      ∃ e, T.IdentifiesCentralizers X x y e ∧ CompatibleAt P Q x y e
end Nonstandard

end Langlands.Endoscopy.LieKernel
