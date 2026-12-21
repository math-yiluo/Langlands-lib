import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactor
import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Quasi-automorphic characters away from a finite set of places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Local.WeightedCharacters

universe u v w t r

variable {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
  {V : Finset (Langlands.Global.FinitePlace F)}

/-- Finite places outside `V`. All archimedean places are omitted from Euler products. -/
abbrev Outside (V : Finset (Langlands.Global.FinitePlace F)) :=
  {v : Langlands.Global.FinitePlace F // v ∉ V}

/-- Semisimple representatives over the chosen Frobenius elements. -/
structure FrobeniusFamily (Fr : Outside V → W) (R : TwistedMatrixLGroup W) where
  matrix : Outside V → ComplexGL R.n
  mem : ∀ v, (matrix v, Fr v) ∈ R.group
  semisimple : ∀ v, Module.End.IsSemisimple (Matrix.toLin' (matrix v).val)

variable {Fr : Outside V → W} {R : TwistedMatrixLGroup W}

/-- Each place permits its own change of representative by the dual group. -/
def FrobeniusFamily.Conjugate (x y : FrobeniusFamily Fr R) : Prop :=
  ∀ v, ∃ g ∈ R.dual, y.matrix v = g * x.matrix v * g⁻¹

/-- Normalized spherical function with double coset eigenvalues `c`, in the
measure convention giving `K` volume one in the group `Haway`. -/
def SphericalEigenvalues {H : Type*} [Group H] (K Haway : Subgroup H) (c : H → ℂ) : Prop :=
  (∀ h ∈ Haway, ∃ s, IsDoubleCosetTransversal K h s) ∧
  ∃ φ : H → ℂ, φ 1 = 1 ∧
    (∀ g ∈ Haway, ∀ a ∈ K, ∀ b ∈ K, φ (a * g * b) = φ g) ∧
    ∀ g ∈ Haway, ∀ h ∈ Haway, ∀ s, IsDoubleCosetTransversal K h s →
      ∑ a ∈ s, φ (g * a) = c h * φ g

/-- Adelic realization of the normalized twisted discrete spectrum, with the dual
coordinates and Satake identification used to label it away from `V`. -/
structure SphericalModel (Fr : Outside V → W) where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  [finiteType : LocallyOfFiniteType G.X.hom]
  reductive : IsConnectedReductive G
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim G.X.hom
  levels : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v))
  A : Type v
  [normA : NormedAddCommGroup A]
  [innerA : InnerProductSpace ℝ A]
  [finiteA : FiniteDimensional ℝ A]
  B : Datum reductive A
  continuous_θ : Continuous B.θ
  continuous_ω : Continuous B.ω
  rational_θ : ∀ g, B.θ g ∈ rationalSubgroup F G ↔ g ∈ rationalSubgroup F G
  rational_ω : ∀ g ∈ rationalSubgroup F G, B.ω g = 1
  away_θ : ∀ g, B.θ g ∈ awayPoints F G V ↔ g ∈ awayPoints F G V
  level_θ : ∀ g, B.θ g ∈ CanonicalSelectedTrace.outside (G := G) levels V ↔
    g ∈ CanonicalSelectedTrace.outside (G := G) levels V
  level_ω : ∀ g ∈ CanonicalSelectedTrace.outside (G := G) levels V, B.ω g = 1
  κ : Type w
  levi : κ → LeviDatum (AdelicGroupPoints F G) (rationalSubgroup F G) B.θ
  HP : κ → Type t
  [normP : ∀ l, NormedAddCommGroup (HP l)]
  [innerP : ∀ l, InnerProductSpace ℂ (HP l)]
  [completeP : ∀ l, CompleteSpace (HP l)]
  HQ : (Σ l, RegularClass (levi l)) → Type t
  [normQ : ∀ i, NormedAddCommGroup (HQ i)]
  [innerQ : ∀ i, InnerProductSpace ℂ (HQ i)]
  [completeQ : ∀ i, CompleteSpace (HQ i)]
  P : ProperTerms Measure.haar B.θ B.ω B.a (rationalSubgroup F G) levi HP HQ
  R : TwistedMatrixLGroup W
  b : W → ComplexGL R.n
  cocycle : IsCocycle R.toMatrixLGroup b
  satake : FrobeniusFamily Fr R → AdelicGroupPoints F G → ℂ
  satake_one : ∀ x, satake x 1 = 1
  spherical : ∀ x, SphericalEigenvalues (CanonicalSelectedTrace.outside (G := G) levels V)
    (awayPoints F G V) (satake x)
  satake_classes : ∀ x y, (∀ g ∈ awayPoints F G V, satake x g = satake y g) ↔ x.Conjugate y
  /-- Allowed infinitesimal characters with the prescribed twist and central restriction. -/
  infinitesimal : Set (CanonicalInfinitesimalCharacter F G smooth)

namespace SphericalModel

attribute [local instance] affine finiteType normA innerA finiteA normP innerP completeP
  normQ innerQ completeQ

variable (M : SphericalModel.{u,v,w,t} Fr)

/-- Invariance of the spherical character under the normalized twist. -/
def Invariant (x : FrobeniusFamily Fr M.R) : Prop :=
  ∀ g ∈ awayPoints F M.G V, M.satake x (M.B.θ g) = (M.B.ω g : ℂ) * M.satake x g

/-- Occurrence in a summand of the discrete part of the twisted trace formula.
A proper summand must be indexed by a regular class. -/
def Occurs (x : FrobeniusFamily Fr M.R) : Prop :=
  M.Invariant x ∧ ∃ ν ∈ M.infinitesimal,
    let s : Label F M.G M.smooth := ⟨ν, M.satake x⟩
    (s.parts M.levels V M.B.action M.B.norm_action).Nonempty ∨
      ∃ i : Σ l, RegularClass (M.levi l),
        (s.parts M.levels V (M.P.ρP i.1) (M.P.norm_ρP i.1)).Nonempty

end SphericalModel
attribute [local instance] SphericalModel.affine SphericalModel.finiteType
  SphericalModel.normA SphericalModel.innerA SphericalModel.finiteA

/-- Elliptic transfer to `M` from an untwisted quasi-split model `N`. The
auxiliary embedding of the endoscopic extension goes into the L-group of `N`.
In the absence of auxiliary data one can take an isomorphism onto this group. -/
structure SphericalTransfer (M N : SphericalModel.{u,v,w,t} Fr) where
  E : EndoscopicDatum M.R M.b
  elliptic : E.IsElliptic
  proper : IsQuasiSplit M.G → M.R.twist ∈ Subgroup.centralizer (M.R.dual : Set _) →
    M.B.ω = 1 → E.dual ≠ M.R.dual
  quasiSplit : IsQuasiSplit N.G
  untwisted : N.R.twist = 1
  trivial : N.B.ω = 1
  embedding : E.group →* N.R.group
  injective : Function.Injective embedding
  continuous : Continuous embedding
  overWeil : ∀ x, (embedding x).val.2 = x.val.2

/-- A fixed collection of groups and auxiliary realizations over one field and
one set of places. The geometric relevance and unramifiedness tests are inputs. -/
structure SphericalSystem (Fr : Outside V → W) (J : Type r) where
  model : J → SphericalModel.{u,v,w,t} Fr
  relevant : ∀ i j, SphericalTransfer (model i) (model j) → Prop
  unramified : ∀ i j, SphericalTransfer (model i) (model j) → Outside V → Prop

variable {J : Type r} (S : SphericalSystem.{u,v,w,t,r} Fr J)

/-- A transfer on chosen representatives. The same element of the endoscopic
extension maps to both Frobenius values, by inclusion and by the auxiliary
embedding respectively. -/
def SphericalTransfer.Matches {M N : SphericalModel.{u,v,w,t} Fr}
    (T : SphericalTransfer M N) (x : FrobeniusFamily Fr M.R) (y : FrobeniusFamily Fr N.R) : Prop :=
  ∀ v, ∃ h : (x.matrix v, Fr v) ∈ T.E.group,
    (T.embedding ⟨(x.matrix v, Fr v), h⟩).val.1 = y.matrix v

/-- Mœglin–Waldspurger X.4.1, p. 1176. The inductive definition is on
representatives and includes change of representatives of the same character. -/
inductive QuasiAutomorphic : ∀ i : J, FrobeniusFamily Fr (S.model i).R → Prop where
  | automorphic {i x} (occurs : (S.model i).Occurs x) : QuasiAutomorphic i x
  | representative {i x y} (same : FrobeniusFamily.Conjugate (R := (S.model i).R) (Fr := Fr) x y) (source : QuasiAutomorphic i x) :
      QuasiAutomorphic i y
  | transfer {i j x y} (T : SphericalTransfer (S.model i) (S.model j))
      (relevant : S.relevant i j T) (unramified : ∀ v, S.unramified i j T v)
      (compat : T.Matches x y) (source : QuasiAutomorphic j y) : QuasiAutomorphic i x

/-- Ambient dual group and extended central weight for an adjoint L-function. -/
structure AdjointTest (R : TwistedMatrixLGroup W) where
  G : Subgroup (ComplexGL R.n)
  inc : R.dual ≤ G
  twist : R.twist ∈ Subgroup.normalizer (G : Set _)
  normal : ∀ a ∈ R.group, a.1 ∈ Subgroup.normalizer (G : Set _)
  α : twistFixed R →* ℂˣ
  onto : Function.Surjective α

/-- The space on which to take the Euler polynomial. -/
abbrev AdjointTest.space (A : AdjointTest R) := adjointWeight A.G (twistFixed R) A.α

/-- The intersection with the Lie centralizer of the translate by `z`. -/
def AdjointTest.centralizer (A : AdjointTest R) (s : ComplexGL R.n) (z : twistFixed R) :=
  A.space ⊓ (matrixAd (s * z.val)).eigenspace 1

/-- An identification with a weight space in the auxiliary model, equivariant
under the whole endoscopic extension. -/
def SphericalTransfer.Identifies {M N : SphericalModel.{u,v,w,t} Fr}
    (T : SphericalTransfer M N) (U : Submodule ℂ (Mat M.R.n)) (B : AdjointTest N.R) : Prop :=
  ∃ e : U ≃ₗ[ℂ] B.space, ∀ (a : T.E.group) (X Y : U),
    Y.val = matrixAd a.val.1 X.val →
    (e Y).val = matrixAd (T.embedding a).val.1 (e X).val

/-- Closure of the chosen adjoint weights under passage to translated
centralizers, with cocycles normalized in the ambient dual groups. -/
def SphericalSystem.Compatible (D : ∀ i, Set (AdjointTest (S.model i).R)) : Prop :=
  ∀ i j (T : SphericalTransfer (S.model i) (S.model j)), S.relevant i j T →
    (∀ v, S.unramified i j T v) → ∀ A ∈ D i,
    (∀ w, T.E.cocycle w ∈ Subgroup.centralizer (A.G : Set _)) ∧
    ∀ z, A.centralizer T.E.s z ≠ ⊥ → ∃ B ∈ D j, T.Identifies (A.centralizer T.E.s z) B

/-- Existence of the continuation with Euler factors for the given weight. -/
def AdjointTest.HasL (A : AdjointTest R) (x : FrobeniusFamily Fr R) : Prop :=
  ∃ (h : ∀ v, ∀ X ∈ A.space, matrixAd (x.matrix v) X ∈ A.space) (L : ℂ → ℂ),
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal) (adjointEuler A.space x.matrix h) L

/-- Mœglin–Waldspurger X.4.1, pp. 1176–1177. Meromorphic continuation for
quasi-automorphic characters by induction from the discrete automorphic case. -/
def QuasiAutomorphicContinuationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
    {V : Finset (Langlands.Global.FinitePlace F)} {Fr : Outside V → W} {J : Type r}
    (S : SphericalSystem.{u,v,w,t,r} Fr J) (D : ∀ i, Set (AdjointTest (S.model i).R)),
    S.Compatible D →
    (∀ i x, (S.model i).Occurs x → ∀ A ∈ D i, A.HasL x) →
    ∀ i x, QuasiAutomorphic S i x → ∀ A ∈ D i, A.HasL x

end Langlands.Stabilization.Local.WeightedCharacters
