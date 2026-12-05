import Langlands.AllFieldBZ.Representation.Derivative.HighestDerivativeTower
import Langlands.AllFieldBZ.Representation.Classification.IrreducibleProductFiniteLengthProof
import Langlands.Representation.Filtration.ExactFunctorDetectedConstituent
import Langlands.Representation.Filtration.ExactFunctorMultiplicityOne
import Langlands.Representation.Filtration.ExactFunctorIrreducibility
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Category.Twist
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-!
# A twist-stable constituent of multiplicity one in a normalized product

Assume that highest positive derivatives of irreducible representations are irreducible
(`GeneralLinearHighestDerivativeIrreducibility`, the first assertion of Zelevinsky 1980,
Theorem 8.1). Then a normalized product `i(π₁, …, π_r)` of irreducible representations has an
irreducible constituent `D` of Jordan–Hölder multiplicity one such that, for every smooth
character `η` of `Fˣ`, if twisting the product by `η ∘ det` gives an isomorphic representation,
twisting `D` by `η ∘ det` gives an equivalent representation. The constituent is the one
detected by the exact functor of a tower of highest derivatives. See the paired Markdown.
-/

noncomputable section

open CategoryTheory

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.AllFieldBZ.Derivative.CharacterTwist

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Every element of `GL_0` is the identity. -/
theorem generalLinear_zero_eq_one {R : Type*} [CommRing R] (g : GeneralLinear 0 R) : g = 1 :=
  Units.ext (Matrix.ext fun i => Fin.elim0 i)

/-- A one-dimensional representation of `GL_0` is a subquotient of every nonzero
representation of `GL_0`. -/
theorem isSubquotient_of_finrank_eq_one_of_nontrivial :
    letI := T.topology
    ∀ (L E : SmoothRep.{0, uF, uV} ℂ (GeneralLinear 0 F.Carrier)),
      Module.finrank ℂ L = 1 → Nontrivial E → SmoothRep.IsSubquotient L E := by
  let _ := T.topology
  intro L E hL hE
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have : Module.Finite ℂ L := Module.finite_of_finrank_pos (by rw [hL]; exact one_pos)
  let e : L ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq L ℂ (hL.trans (Module.finrank_self ℂ).symm)
  let f : L →ₗ[ℂ] E := (LinearMap.toSpanSingleton ℂ E w).comp e.toLinearMap
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.injective
    have hsub : (e x - e y) • w = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw)
  let φ : L.representation.IntertwiningMap E.representation :=
    { toLinearMap := f
      isIntertwining' := fun g => by
        rw [generalLinear_zero_eq_one g, map_one, map_one]
        exact LinearMap.ext fun v => rfl }
  exact SmoothRep.isSubquotient_iff_exists.mpr
    ⟨L, SmoothRep.ofHom φ, 𝟙 L, hf, Function.surjective_id⟩

/-- If highest positive derivatives of irreducible representations are irreducible, a
normalized product `P = i(π₁, …, π_r)` of irreducible representations of a block shape of
`n > 0` has an irreducible constituent `D` of multiplicity one such that, for every smooth
character `η` of `Fˣ` with `(η ∘ det) ⊗ P ≅ P`, the twist `(η ∘ det) ⊗ D` is equivalent to
`D`. -/
theorem exists_twistStable_constituent
    (hI : GeneralLinearHighestDerivativeIrreducibility.{uF, uV} F T) {n : ℕ} (hn : 0 < n)
    (B : BlockShape n) :
    letI := T.topology
    ∀ (π : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier)),
      (∀ i, (π i).IsIrreducible) →
      ∃ D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier),
        D.IsIrreducible ∧
        HasJordanHolderMultiplicity ((T.normalizedProductInductionFunctor B).obj π).obj
          D.obj 1 ∧
        ∀ (η : Induction.SmoothCharacter ℂ F.Carrierˣ),
          Nonempty ((SmoothRep.twistFunctor (determinantCharacter T η n)
              (isOpen_ker_determinantCharacter T η n)).obj
                ((T.normalizedProductInductionFunctor B).obj π) ≅
            (T.normalizedProductInductionFunctor B).obj π) →
          Nonempty (((SmoothRep.twistFunctor (determinantCharacter T η n)
            (isOpen_ker_determinantCharacter T η n)).obj D).representation.Equiv
              D.representation) := by
  let _ := T.topology
  intro π hπ
  obtain ⟨ψ⟩ := @HarmonicAnalysis.nonempty_unitaryAdditiveCharacter F.Carrier _ T.valuativeRel
    T.topology T.localField
  let P := (T.normalizedProductInductionFunctor B).obj π
  obtain ⟨l, hl⟩ : ∃ l, B.length = l + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have hempty : IsEmpty (Fin B.length) := ⟨fun i => by have := i.isLt; omega⟩
    have hn0 : n = 0 := by simpa using B.sum_eq.symm
    omega
  have htower : HighestDerivativeTower.{uF, max uF uV} T ψ n P :=
    HighestDerivativeTower.normalizedProduct T ψ (HighestDerivativeTower.of_isIrreducible T ψ hI)
      l B hl π hπ
  obtain ⟨J, hJ, hJP, hJtw⟩ := HighestDerivativeTower.exists_functor T ψ htower
  let _ : J.PreservesZeroMorphisms := ExactFunctorIrreducibility.preservesZero_of_exact J hJ
  have hfin : P.HasFiniteLength :=
    Langlands.AllFieldBZ.Classification.irreducibleProductFiniteLength.{uF, uV} F T n hn B π hπ
  have hJPirr : (J.obj P).IsIrreducible :=
    ExactFunctorIrreducibility.isIrreducible_of_finrank_eq_one (J.obj P) hJP
  let data := ExactFunctorDetectedConstituent.choose J hJ P hfin hJPirr
  have hTD : SmoothRep.IsSubquotient (J.obj P) (J.obj data.constituent) :=
    isSubquotient_of_finrank_eq_one_of_nontrivial T (J.obj P) (J.obj data.constituent) hJP
      data.image_nontrivial
  have hJT : HasJordanHolderMultiplicity (J.obj P).obj (J.obj P).obj 1 :=
    (irreducibleMultiplicity.2 ℂ _ (J.obj P).obj (J.obj P).obj hJPirr 1).mpr
      (Or.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)
  refine ⟨data.constituent, data.irreducible,
    (SmoothRep.multiplicity_one_of_exactImage J hJ hfin data.irreducible data.occurs
      hJPirr hTD hJT).1, fun η hη => ?_⟩
  obtain ⟨eP⟩ := hη
  let Tw := SmoothRep.twistFunctor (determinantCharacter T η n)
    (isOpen_ker_determinantCharacter T η n)
  have hexact : Langlands.Derivative.Mirabolic.MapsShortExactIntertwiners Tw :=
    fun _ _ _ _ _ hi hq he => ⟨hi, he, hq⟩
  have hTwirr : (Tw.obj data.constituent).IsIrreducible :=
    (SmoothRep.isIrreducible_twist_iff (determinantCharacter T η n)
      (isOpen_ker_determinantCharacter T η n) data.constituent).mpr data.irreducible
  have hTwocc : SmoothRep.IsSubquotient (Tw.obj data.constituent) P :=
    (ExactSmoothTransport.map_isSubquotient Tw hexact data.occurs).of_iso_right eP
  obtain ⟨eJ⟩ := hJtw η data.constituent
  have hJTw : Nontrivial (J.obj (Tw.obj data.constituent)) :=
    @Equiv.nontrivial _ _ eJ.toEquiv data.image_nontrivial
  exact ⟨(data.equivalence (Tw.obj data.constituent) hTwirr hTwocc hJTw).symm⟩

end Langlands.AllFieldBZ.Derivative
