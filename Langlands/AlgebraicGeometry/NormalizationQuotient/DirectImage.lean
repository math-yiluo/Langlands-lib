import Langlands.AlgebraicGeometry.NormalizationQuotient.Neighborhood
import Langlands.AlgebraicGeometry.NormalizationQuotient.Sections
import Langlands.AlgebraicGeometry.Modules.FiniteProjectiveAffineLocalBases

/-! # Local freeness and base change of the normalization quotient -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AlgebraicGeometry
namespace NormalizationQuotient
open Modules
variable {S X Y : Scheme.{u}}

private lemma restriction_iso (i : X ⟶ Y) (N : X.Modules) (M : Y.Modules)
    (e : (Scheme.Modules.pushforward i).obj N ≅ M) {V W : Y.Opens} (h : V ≤ W)
    (he : i ⁻¹ᵁ V = i ⁻¹ᵁ W) : IsIso (M.presheaf.map (homOfLE h).op) := by
  have ht : IsIso (((Scheme.Modules.pushforward i).obj N).presheaf.map (homOfLE h).op) := by
    rw [Scheme.Modules.pushforward_obj_presheaf_map]
    have : IsIso ((Opens.map i.base).map (homOfLE h)) :=
      ⟨homOfLE he.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    infer_instance
  change IsIso (((Scheme.Modules.toPresheaf Y).obj
    ((Scheme.Modules.pushforward i).obj N)).map (homOfLE h).op) at ht
  have hnat := ((Scheme.Modules.toPresheaf Y).mapIso e).hom.naturality (homOfLE h).op
  exact IsIso.of_isIso_fac_left hnat.symm

private lemma projective_transfer (y : Y ⟶ S) (M : Y.Modules) {U : S.Opens} {V : Y.Opens}
    (h : V ≤ y ⁻¹ᵁ U) (hi : IsIso (M.presheaf.map (homOfLE h).op))
    (hp : letI := Module.compHom Γ(M, V) (y.appLE U V h).hom
          Module.Finite Γ(S, U) Γ(M, V) ∧ Module.Projective Γ(S, U) Γ(M, V)) :
    Module.Finite Γ(S, U) Γ((Scheme.Modules.pushforward y).obj M, U) ∧
    Module.Projective Γ(S, U) Γ((Scheme.Modules.pushforward y).obj M, U) := by
  let := Module.compHom Γ(M, V) (y.appLE U V h).hom
  let L : Γ((Scheme.Modules.pushforward y).obj M, U) →ₗ[Γ(S, U)] Γ(M, V) :=
    { toFun := M.presheaf.map (homOfLE h).op
      map_add' := map_add _
      map_smul' := fun r x => Scheme.Modules.map_smul M (homOfLE h) (y.app U r) x }
  let E := LinearEquiv.ofBijective L ((ConcreteCategory.isIso_iff_bijective _).mp hi)
  obtain ⟨hf, hp⟩ := hp
  exact ⟨Module.Finite.equiv E.symm, Module.Projective.of_equiv E.symm⟩

private lemma finite_basis (M : X.Modules) [M.IsQuasicoherent]
    (hp : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Module.Finite Γ(X, U) Γ(M, U) ∧ Module.Projective Γ(X, U) Γ(M, U)) :
    Langlands.Scheme.Modules.HasFiniteLocalBasis M := by
  classical
  have hl (x : X) : ∃ (n : ℕ) (U : X.Opens), x ∈ U ∧ Nonempty
      (M.restrict U.ι ≅ SheafOfModules.free
        (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n))) := by
    obtain ⟨U, hU, hxU, hf, hproj⟩ := hp x
    let P := M.restrict hU.fromSpec
    let e : moduleSpecΓFunctor.obj P ≃ₗ[Γ(X, U)] Γ(M, U) :=
      (FieldGlobalFunctions.affineChartSectionsIso M hU).toLinearEquiv
    have : Module.Finite Γ(X, U) (moduleSpecΓFunctor.obj P) :=
      Module.Finite.equiv e.symm
    have : Module.Projective Γ(X, U) (moduleSpecΓFunctor.obj P) :=
      Module.Projective.of_equiv e.symm
    let t : Spec Γ(X, U) := hU.isoSpec.hom ⟨x, hxU⟩
    have ht : hU.fromSpec t = x := by
      change (hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι) ⟨x, hxU⟩ = x
      simp
    obtain ⟨n, W, htW, ⟨eW⟩⟩ :=
      DerivedSections.exists_freeNeighborhood_of_finite_projective P t
    let j := W.ι ≫ hU.fromSpec
    let E : M.restrict j ≅ SheafOfModules.free
        (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin n)) :=
      (Scheme.Modules.restrictFunctorComp W.ι hU.fromSpec).app M ≪≫ eW
    exact ⟨n, j.opensRange, ⟨⟨t, htW⟩, ht⟩,
      ⟨DerivedSections.freeChartOnOpensRange M j _ E⟩⟩
  choose n U hx e using hl
  refine ⟨Langlands.Scheme.Modules.freeNeighborhoodGenerators M U hx
      (fun x => ULift.{u} (Fin (n x))) (fun x => (e x).some),
    Langlands.Scheme.Modules.freeNeighborhoodGenerators_isLocallyFreeData M U hx
      (fun x => ULift.{u} (Fin (n x))) (fun x => (e x).some), ?_⟩
  constructor
  intro x
  change ((SheafOfModules.free.generatingSections
    (ULift.{u} (Fin (n x)))).ofEpi _).IsFiniteType
  exact ⟨inferInstanceAs (Finite (ULift.{u} (Fin (n x))))⟩

end NormalizationQuotient
open NormalizationQuotient

/-- Ngô, Proposition 5.1.2 (1), with compatibility under arbitrary base change. -/
theorem normalizationQuotientDirectImage : NormalizationQuotientDirectImageStatement.{u} := by
  intro S Y Z y ξ hy hξ
  have : IsFinite ξ := (simultaneousNormalizationFibers S Y Z y ξ hy hξ).1
  have : IsProper y := hy.1.isProper
  have : Smooth (ξ ≫ y) := hξ.2.2.2.1
  have := NormalizationQuotient.surjective y ξ hξ
  have := NormalizationQuotient.geometricallyReduced y ξ hy hξ
  have := support_finite y ξ hy hξ
  let i := (supportIdeal ξ).subschemeι
  let Q := normalizationQuotient ξ
  obtain ⟨N, hN, _, ⟨e⟩⟩ := Scheme.Modules.exists_module_on_schemeTheoreticSupport Q
  have := directImage_qc y i N Q e
  have hb : Langlands.Scheme.Modules.HasFiniteLocalBasis ((Scheme.Modules.pushforward y).obj Q) := by
    apply finite_basis
    intro s
    obtain ⟨U, hu, hs, V, hv, h, he⟩ := affine_neighborhood y i hy.1 s
    exact ⟨U, hu, hs, projective_transfer y Q h (restriction_iso i N Q e h he)
      (projective_sections y ξ hu hv h he)⟩
  obtain ⟨q, hfree, hft⟩ := hb
  refine ⟨⟨q, hfree⟩, ⟨q, hft⟩, ?_⟩
  intro T t
  exact ⟨isIso_of_affine_support t y _ _ i (IsPullback.of_hasPullback y t) N Q e,
    quotient_comparison y ξ t⟩

end Langlands.AlgebraicGeometry
