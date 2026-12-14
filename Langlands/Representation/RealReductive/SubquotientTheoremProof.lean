import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InductionBasicProof
import Langlands.Representation.RealReductive.IrreducibleAdmissibleCharactersProof
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof
import Langlands.Representation.RealReductive.SubquotientTheorem

/-! # The subquotient theorem for irreducible admissible Hilbert representations -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem exists_specifiedInfinitesimalCharacter (R : RealReductiveGroup 𝔸 G)
    {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (h : HasInfinitesimalCharacter dπ) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, HasSpecifiedInfinitesimalCharacter R dπ χ := by
  let scalar : ℂ →ₐ[ℂ] Module.End ℂ V := Algebra.ofId ℂ (Module.End ℂ V)
  let e := AlgEquiv.ofInjectiveField scalar
  let action := (UniversalEnvelopingAlgebra.lift ℂ dπ).comp R.envelopingCenter.val
  let central := action.codRestrict scalar.range fun z => by
    obtain ⟨c, hc⟩ := h z.val z.property
    exact ⟨c, hc.symm⟩
  refine ⟨e.symm.toAlgHom.comp central, fun z => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (central z))).symm

/-- In the Hilbert subquotient theorem, the inducing type can be chosen unitary and the
induced Hilbert representation is admissible. -/
theorem exists_admissible_principalSeries_subquotient
    (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)
    (hR : R.IsInnerType) (hirr : π.IsIrreducible)
    (hadm : Langlands.Archimedean.IsAdmissible π.action R.maximalCompact) :
    ∃ (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
      (ν : P.ComplexDual),
      IsMinimalParabolicPair P ∧ σ.IsIrreducible ∧ FiniteDimensional ℂ σ.Space ∧
      σ.IsUnitary ∧
      let induced := P.normalizedInduction σ ν
      Langlands.Archimedean.IsAdmissible induced.action R.maximalCompact ∧
      let V := harishChandraSpace R π.toFrechet
      let I := harishChandraSpace R induced.toFrechet
      ∃ (ρV : Representation ℂ R.maximalCompact V)
        (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
        (ρI : Representation ℂ R.maximalCompact I)
        (dI : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ I),
        IsHarishChandraModuleOf R π.toFrechet ρV dV ∧
          IsHarishChandraModuleOf R induced.toFrechet ρI dI ∧
          ∃ (W : Submodule ℂ I) (hW : IsGKSubmodule ρI dI W) (q : W →ₗ[ℂ] V),
            IsGKSubquotientMap ρV dV hW q := by
  obtain ⟨P, hP⟩ := minimalParabolicPairExistence 𝔸 G R
  have hP' : Archimedean.IsMinimalParabolicPair P := fun X hd hc =>
    hP (X : 𝔸) X.2 hd fun H hH => (hc H hH).symm
  let ρ := harishChandraKAction R π.toFrechet
  let dπ := harishChandraLieAction R π.toFrechet
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let X := GKModule.ofRepresentation π.toFrechet ρ dπ hHC
  have hadmF : IsAdmissibleLC π.toFrechet.action R.maximalCompact := hadm
  have hX : X.IsIrreducible :=
    (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadmF hHC).mp hirr
  have : Nontrivial X.Space := hX.1
  have hscalar : HasInfinitesimalCharacter X.lieAction :=
    ((irreducibleAdmissibleCharacters 𝔸 G R π.toFrechet hirr hadmF).2 ρ dπ hHC).1 hR
  obtain ⟨χ, hχ⟩ := exists_specifiedInfinitesimalCharacter R X.lieAction hscalar
  obtain ⟨d, Y, f, hf, hinj⟩ :=
    algebraicMinimalPrincipalSeriesSubrepresentation.{u,v,w,w} 𝔸 G R hR P hP X hX χ hχ
  let V := harishChandraSpace R π.toFrechet
  let I := harishChandraSpace R (P.normalizedInduction d.inducing d.exponent).toFrechet
  let f' : V →ₗ[ℂ] I := f
  have hfK (k : R.maximalCompact) (x : V) :
      f' (ρ k x) = Y.compactAction k (f' x) := hf.1 k x
  have hfL (Z : R.complexLieAlgebra) (x : V) :
      f' (dπ Z x) = Y.lieAction Z (f' x) := hf.2 Z x
  obtain ⟨_, hb⟩ := (inductionBasicStatement 𝔸 G R P hR).2.2 d.inducing d.unitary d.irreducible
  have hW : IsGKSubmodule Y.compactAction Y.lieAction (LinearMap.range f') := by
    constructor
    · rintro k _ ⟨x, rfl⟩
      exact ⟨ρ k x, hfK k x⟩
    · rintro Z _ ⟨x, rfl⟩
      exact ⟨dπ Z x, hfL Z x⟩
  let e := LinearEquiv.ofInjective f' hinj
  refine ⟨P, d.inducing, d.exponent, hP', d.irreducible, d.finiteDimensional, d.unitary,
    (hb d.exponent).1, ρ, dπ, Y.compactAction, Y.lieAction, hHC, Y.isHarishChandraModule,
    LinearMap.range f', hW, e.symm.toLinearMap, e.symm.surjective, ?_, ?_⟩
  · intro k y
    have hy := congrArg Subtype.val (e.apply_symm_apply y)
    change f' (e.symm y) = y.val at hy
    apply e.injective
    change e (e.symm _) = e (ρ k (e.symm y))
    refine (e.apply_symm_apply _).trans ?_
    apply Subtype.ext
    change Y.compactAction k y.val = f' (ρ k (e.symm y))
    rw [hfK, hy]
  · intro Z y
    have hy := congrArg Subtype.val (e.apply_symm_apply y)
    change f' (e.symm y) = y.val at hy
    apply e.injective
    change e (e.symm _) = e (dπ Z (e.symm y))
    refine (e.apply_symm_apply _).trans ?_
    apply Subtype.ext
    change Y.lieAction Z y.val = f' (dπ Z (e.symm y))
    rw [hfL, hy]

theorem subquotientTheorem :
    SubquotientTheoremStatement.{u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π hR hirr hadm
  obtain ⟨P, σ, ν, hP, hσ, hfd, _, _, hquot⟩ :=
    exists_admissible_principalSeries_subquotient R π hR hirr hadm
  exact ⟨P, σ, ν, hP, hσ, hfd, hquot⟩

end Langlands.RealReductive
