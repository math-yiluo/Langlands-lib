import Langlands.Stabilization.Global.HeckeConvolution

/-! # The finite expansion on displayed spectral pairs -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral HeckeSpectrum HeckeRegroup HeckeOrigin HeckeBiInvariant
universe v w

namespace HeckeDisplayed

/-- A pointwise finite family of linear forms, regarded as a single linear map. -/
def linear {E J : Type*} [AddCommGroup E] [Module ℂ E] (P : J → E →ₗ[ℂ] ℂ)
    (hf : ∀ f, (Function.support fun j => P j f).Finite) : E →ₗ[ℂ] (J →₀ ℂ) where
  toFun f := Finsupp.ofSupportFinite _ (hf f)
  map_add' f g := Finsupp.ext fun j => (P j).map_add f g
  map_smul' a f := Finsupp.ext fun j => (P j).map_smul a f

variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} T K ram I} {d : I → ℂ}
  {V : Finset (FinitePlace F)}
  (e : X.D.space → T.Test) (N : AdelicSpectralNorms T)
  (U : Display (X := X) S d V) (t : ℝ)

local notation "InfChar" => CanonicalInfinitesimalCharacter F X.G T.smooth

/-- The same index set used by the fixed-radius selected trace. -/
def index : Set (InfChar × K.Character V) :=
  {a | a ∈ U.pairs ∧ N.imaginarySize a.1 = t}

def pair (a : index N U t) : U.pairs := ⟨a.val, a.property.1⟩

def intoShell (a : index N U t) : Shell N t × K.Character V :=
  (⟨a.val.1, a.property.2⟩, a.val.2)

/-- The displayed pairs carry actual partial traces and the same spherical
eigenvalues as their compatible families. -/
structure AtShell (L : X.D.space →ₗ[ℂ] ℂ) (Q : X.Level V →ₗ[ℂ] (↥(index N U t) →₀ ℂ)) : Prop where
  value : ∀ f a, Q f a = S.trace (S.part d V a.val.1 a.val.2) (e (includeLevel f))
  total : ∀ f, HasSum (fun a => Q f a) (L (includeLevel f))
  bound : ∀ b : X.D.Bound, ∃ s : Finset (index N U t),
    ∀ f : X.Level V, X.D.HasBound b f.val → (Q f).support ⊆ s
  eigen : ∀ (f : X.Level V) (h : X.U.SphericalTest V), ∃ g : X.Level V,
    g.val = convolve h f.val ∧ ∀ a, Q g a = transform h (U.family (pair N U t a)).val * Q f a

theorem injective : Function.Injective (intoShell N U t) := by
  intro a b h
  exact Subtype.ext (Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1) (Prod.mk.inj h).2)

theorem outside (φ : T.Test) (a : Shell N t × K.Character V)
    (h : a ∉ Set.range (intoShell N U t)) : S.trace (S.part d V a.1.val a.2) φ = 0 := by
  by_contra hn
  obtain ⟨i, hi, _⟩ := HeckeShellTypes.nonzero_part S d V _ _ φ hn
  have hmem := U.complete a.1.val a.2 (fun hz => hi (congrFun hz i))
  exact h ⟨⟨(a.1.val, a.2), hmem, a.1.property⟩, rfl⟩

variable (he : ∀ f, (e f).val = f.val) (C : X.TestChart T K)
  (hd : S.IsSemiFinite N d)

include he C hd in
theorem support (hs : HeckeShellTypesStatement.{v,w}) (b : X.D.Bound) :
    ∃ s : Finset (index N U t), ∀ f : X.Level V, X.D.HasBound b f.val →
      ∀ a : index N U t, S.trace (S.part d V a.val.1 a.val.2) (e (includeLevel f)) ≠ 0 → a ∈ s := by
  obtain ⟨s, h⟩ := HeckeShellTypes.finite_shell hs C S N d hd V U.contains b t
  have hf := s.finite_toSet.preimage (injective N U t).injOn
  refine ⟨hf.toFinset, fun f hb a ha => hf.mem_toFinset.mpr ?_⟩
  exact @h (e (includeLevel f)) (by rw [he]; exact hb) (intoShell N U t a) ha

include he C hd in
theorem at_shell (hs : HeckeShellTypesStatement.{v,w}) (hc : HeckeConvolutionStatement.{v,w})
    (L : X.D.space →ₗ[ℂ] ℂ) (P : InfChar → K.Character V → X.D.space →ₗ[ℂ] ℂ)
    (hP : ∀ ν c f, P ν c f = S.trace (S.part d V ν c) (e f))
    (hsum : ∀ f : X.Level V,
      let terms := fun a : Shell N t × K.Character V => P a.1.val a.2 (includeLevel f)
      Summable terms → HasSum terms (L (includeLevel f))) :
    ∃ Q, AtShell e N U t L Q := by
  let inc : X.Level V →ₗ[ℂ] X.D.space := Submodule.inclusion (fun _ h => h.1)
  let A : index N U t → X.Level V →ₗ[ℂ] ℂ := fun a => (P a.val.1 a.val.2).comp inc
  have hA (f : X.Level V) (a : index N U t) :
      A a f = S.trace (S.part d V a.val.1 a.val.2) (e (includeLevel f)) := hP _ _ _
  have hfin (f : X.Level V) : (Function.support fun a => A a f).Finite := by
    obtain ⟨b, hb⟩ := f.property.1.2.2.2
    obtain ⟨s, h⟩ := support e N U t he C hd hs b
    exact s.finite_toSet.subset (fun a ha => h f hb a (by rw [← hA]; exact ha))
  let Q := linear A hfin
  have hQ (f : X.Level V) (a : index N U t) :
      Q f a = S.trace (S.part d V a.val.1 a.val.2) (e (includeLevel f)) := hA f a
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · intro f
    let terms := fun a : Shell N t × K.Character V => P a.1.val a.2 (includeLevel f)
    have hz (a) (ha : a ∉ Set.range (intoShell N U t)) : terms a = 0 :=
      (hP _ _ _).trans (outside N U t _ a ha)
    have hfinite : (Function.support terms).Finite := by
      obtain ⟨b, hb⟩ := f.property.1.2.2.2
      obtain ⟨s, h⟩ := HeckeShellTypes.finite_shell hs C S N d hd V U.contains b t
      apply s.finite_toSet.subset
      intro a ha
      apply h (e (includeLevel f)) (by rw [he]; exact hb)
      exact fun hz => ha ((hP _ _ _).trans hz)
    exact ((injective N U t).hasSum_iff hz).mpr (hsum f (summable_of_hasFiniteSupport hfinite))
  · intro b
    obtain ⟨s, h⟩ := support e N U t he C hd hs b
    exact ⟨s, fun f hb a ha => h f hb a (by rw [← hQ]; exact Finsupp.mem_support_iff.mp ha)⟩
  · intro f h
    obtain ⟨g, hg, htr⟩ := hc e he S d V f h
    refine ⟨g, hg, fun a => ?_⟩
    rw [hQ, hQ]
    exact htr _ _ _ (U.satake (pair N U t a))

end HeckeDisplayed

/-- The radius pieces of a semi-finite spectrum are linear forms admitting a
finite expansion on every display, uniformly on each bounded set of tests. -/
def HeckeDisplayedStatement : Prop :=
  HeckeBiInvariantStatement.{v,w} → HeckeShellTypesStatement.{v,w} →
  HeckeConvolutionStatement.{v,w} → AdelicTestTypesStatement →
  AdelicUnitSumStatement.{v,w} → AdelicLevelSumStatement.{v,w,0} → HeckeRegroupStatement.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {I : Type w},
    X.TestChart T K → ∀ (e : X.D.space → T.Test), (∀ f, (e f).val = f.val) →
    ∀ (S : AdelicSpectrum.{v,w} T K ram I) (N : AdelicSpectralNorms T) (d : I → ℂ),
    S.IsSemiFinite N d →
    ∃ L : ℝ → X.D.space →ₗ[ℂ] ℂ, (∀ t f, L t f = piece S N d t (e f)) ∧
      ∀ (V : Finset (FinitePlace F)) (U : Display (X := X) S d V) (t : ℝ),
        ∃ Q, HeckeDisplayed.AtShell e N U t (L t) Q

end Langlands.Stabilization.Global
