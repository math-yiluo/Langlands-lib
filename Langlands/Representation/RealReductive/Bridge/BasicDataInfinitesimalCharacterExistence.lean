import Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.LanglandsDecompositionStatement
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Cartan subalgebras and infinitesimal characters of basic inducing data

For basic data `(P, δ, ν)` of a linear real reductive group of inner type:

* the compact Cartan subalgebra of `𝔪 = P.zeroLeviLieAlgebra` given by cuspidality of `P` is,
  through the identification of `𝔪` with the Lie algebra of `M = P.zeroLevi`, a θ-stable
  Cartan subalgebra of the Lie algebra of `M`;
* `M` is of inner type (the Levi is of inner type by the Langlands decomposition), `δ` is
  irreducible and unitary, hence admissible, and by the theorem on irreducible admissible
  representations the centre of `U(𝔪_ℂ)` acts on the Harish-Chandra module of `δ` by scalars,
  which form an algebra character. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- The image of a Cartan subalgebra under an isomorphism of Lie algebras is a Cartan
subalgebra. -/
theorem LieSubalgebra.isCartanSubalgebra_map {K L L' : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L')
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    (H.map e.toLieHom).IsCartanSubalgebra where
  nilpotent :=
    (LieSubalgebra.equivMapOfInjective (K := H) (f := e.toLieHom)
      e.injective).nilpotent_iff_equiv_nilpotent.mp inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    obtain ⟨y, rfl⟩ := e.surjective x
    refine ⟨y, ?_, rfl⟩
    have hy : y ∈ H.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro z hz
      have h := (LieSubalgebra.mem_normalizer_iff _ _).mp hx (e z) ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwe⟩ := h
      have : w = ⁅y, z⁆ := e.injective (hwe.trans (e.toLieHom.map_lie y z).symm)
      rwa [← this]
    rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hy
    exact hy

/-- An infinitesimal character in the sense that every central element acts by a scalar is an
algebra character of the centre. -/
theorem exists_hasSpecifiedInfinitesimalCharacter {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) {V : Type w}
    [AddCommGroup V] [Module ℂ V] (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (h : HasInfinitesimalCharacter dπ) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨(UniversalEnvelopingAlgebra.lift ℂ (0 : R.complexLieAlgebra →ₗ⁅ℂ⁆ ℂ)).comp
      R.envelopingCenter.val, fun z => ?_⟩
    exact LinearMap.ext fun x => Subsingleton.elim _ _
  · have hinj : Function.Injective (algebraMap ℂ (Module.End ℂ V)) :=
      (algebraMap ℂ (Module.End ℂ V)).injective
    choose c hc using h
    let φ : R.envelopingCenter →ₐ[ℂ] Module.End ℂ V :=
      (UniversalEnvelopingAlgebra.lift ℂ dπ).comp R.envelopingCenter.val
    let f : R.envelopingCenter → ℂ := fun z => c z z.2
    have key : ∀ z, algebraMap ℂ (Module.End ℂ V) (f z) = φ z := fun z => (hc z z.2).symm
    refine ⟨{ toFun := f
              map_one' := hinj <| by rw [key, map_one, map_one]
              map_mul' := fun x y => hinj <| by rw [key, map_mul, map_mul, key, key]
              map_zero' := hinj <| by rw [key, map_zero, map_zero]
              map_add' := fun x y => hinj <| by rw [key, map_add, map_add, key, key]
              commutes' := fun r => hinj <| by
                rw [key, AlgHom.commutes, Algebra.algebraMap_self_apply] },
      fun z => (key z).symm⟩

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- The Lie algebra `𝔪 = P.zeroLeviLieAlgebra` (inside `𝔤`) and the Lie algebra of
`M = P.zeroLevi` (inside `𝔸`) are isomorphic through the identity of `𝔸`. -/
def zeroLeviLieAlgebraEquiv :
    P.zeroLeviLieAlgebra ≃ₗ⁅ℝ⁆ P.zeroLevi.lieAlgebra where
  toFun X := ⟨((X : R.lieAlgebra) : 𝔸),
    (Langlands.RealReductive.zeroLeviLieAlgebra 𝔸 G R P _).mpr ⟨(X : R.lieAlgebra).2, X.2⟩⟩
  invFun Y := ⟨⟨(Y : 𝔸), ((Langlands.RealReductive.zeroLeviLieAlgebra 𝔸 G R P _).mp Y.2).1⟩,
    ((Langlands.RealReductive.zeroLeviLieAlgebra 𝔸 G R P _).mp Y.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {P}

/-- **A θ-stable Cartan subalgebra of the zero Levi.** For a cuspidal parabolic pair, the
compact Cartan subalgebra of `𝔪` is a θ-stable Cartan subalgebra of the Lie algebra of `M`. -/
theorem IsCuspidal.exists_isThetaStableCartan (hP : P.IsCuspidal) :
    ∃ T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra, P.zeroLevi.IsThetaStableCartan T := by
  obtain ⟨𝔥, h𝔥, hk⟩ := hP
  let e := P.zeroLeviLieAlgebraEquiv
  have hfix : ∀ Y ∈ 𝔥.map e.toLieHom, P.zeroLevi.lieCartan Y = Y := by
    rintro _ ⟨X, hX, rfl⟩
    apply Subtype.ext
    have hX' : R.dagger ((X : R.lieAlgebra) : 𝔸) = -((X : R.lieAlgebra) : 𝔸) := hk X hX
    change -R.dagger ((X : R.lieAlgebra) : 𝔸) = ((X : R.lieAlgebra) : 𝔸)
    rw [hX', neg_neg]
  refine ⟨𝔥.map e.toLieHom, LieSubalgebra.isCartanSubalgebra_map e 𝔥, le_antisymm ?_ ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    rw [hfix Y hY]
    exact hY
  · intro Y hY
    exact ⟨Y, hY, hfix Y hY⟩

/-- **Infinitesimal character of basic inducing data.** If `M = P.zeroLevi` is of inner type,
the representation `δ` of basic data has an infinitesimal character on its Harish-Chandra
space. -/
theorem IsBasicData.exists_infinitesimalCharacter
    {δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (hM : P.zeroLevi.IsInnerType) (h : P.IsBasicData δ ν) :
    ∃ χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi δ.toFrechet χσ := by
  have hirr := h.isIrreducible
  have hadm := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary δ hirr h.isUnitary
  have hadmLC : IsAdmissibleLC δ.toFrechet.action P.zeroLevi.maximalCompact := by
    intro d τ hτ
    let : FiniteDimensional ℂ (intertwiners δ.action P.zeroLevi.maximalCompact d τ) :=
      hadm d τ hτ
    apply Submodule.finiteDimensional_of_le
      (S₂ := intertwiners δ.action P.zeroLevi.maximalCompact d τ)
    intro T hT k x
    exact hT k x
  have hHC := isHarishChandraModuleOf_harishChandra P.zeroLevi δ.toFrechet
  have hinf := ((irreducibleAdmissibleCharacters _ _ P.zeroLevi δ.toFrechet hirr hadmLC).2
    _ _ hHC).1 hM
  obtain ⟨χ, hχ⟩ := exists_hasSpecifiedInfinitesimalCharacter P.zeroLevi _ hinf
  exact ⟨χ, _, _, hHC, hχ⟩

end ParabolicPair

/-- **Inducing data of basic representations.** For a linear real reductive group of inner
type, the Langlands decomposition (the Levi is of inner type) and the description of the Lie
algebra of the zero Levi (`zeroLeviLieAlgebra`) give every basic datum a θ-stable Cartan
subalgebra of the zero Levi and an infinitesimal character of the inducing representation. -/
theorem basicDataInfinitesimalCharacterData (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (hS51 : LanglandsDecompositionStatement.{u, v}) :
    BasicDataInfinitesimalCharacterData.{u, v, w} R := by
  intro P δ ν₀ hbasic
  have hL := (hS51 𝔸 G R P hR).2.2.1
  exact ⟨ParabolicPair.IsCuspidal.exists_isThetaStableCartan hbasic.1,
    hbasic.exists_infinitesimalCharacter (P.zeroLevi_isInnerType hL)⟩

end Langlands.RealReductive
