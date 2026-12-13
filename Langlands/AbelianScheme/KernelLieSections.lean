import Langlands.AbelianScheme.LieFunctor
import Langlands.GroupScheme.IdentityCotangentSections
import Langlands.AlgebraicGeometry.SectionTangentNaturality
import Langlands.AlgebraicGeometry.Modules.CoherentClosure
import Langlands.RingTheory.Smooth.SectionJetConormal
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Lie sections of finite group schemes and of closed subgroups -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Scheme Langlands.Scheme.SectionPoint Langlands.AlgebraicGeometry.Picard

namespace Langlands.AbelianScheme.FrobeniusLieRank

variable {k : Type} [Field k]

private theorem tangentMap_injective {X Y : Over (Spec (.of k))} (f : X ⟶ Y)
    [IsClosedImmersion f.left] (e : Over.mk (𝟙 _) ⟶ X) (d : Over.mk (𝟙 _) ⟶ Y)
    (w : e ≫ f = d) :
    Function.Injective ((Langlands.Scheme.Modules.dualMap
      (sectionCotangentMap f e d (by rw [← w]; rfl))).app ⊤) := by
  subst d
  intro x y h
  let := stalkAlgebraOver X.hom (e.left (IsLocalRing.closedPoint k))
  let := (rationalStalkAugmentation X.hom e.left (Over.w e)).toRingHom.toAlgebra
  apply (tangentSpaceAtPointDerivationEquiv X e).injective
  apply Derivation.ext
  intro z
  obtain ⟨a, rfl⟩ := f.left.stalkMap_surjective (e.left (IsLocalRing.closedPoint k)) z
  obtain ⟨U, hU, b, rfl⟩ := Y.left.presheaf.exists_germ_eq a
  rw [Scheme.Hom.germ_stalkMap_apply,
    ← tangentSpaceAtPointDerivationEquiv_dualMap f e (e ≫ f) rfl x U hU b hU,
    ← tangentSpaceAtPointDerivationEquiv_dualMap f e (e ≫ f) rfl y U hU b hU, h]

/-- The actual map of global Lie sections is injective for a closed immersion. -/
theorem lieMap_injective {G H : GroupScheme (Spec (.of k))} (i : G ⟶ H)
    [IsClosedImmersion i.hom.hom.left] :
    Function.Injective ((GroupScheme.lieMap i).app ⊤) := by
  exact tangentMap_injective i.hom.hom (Over.homMk G.identitySection G.identitySection_comp)
    (Over.homMk H.identitySection H.identitySection_comp)
    (Over.OverMorphism.ext (identitySection_naturality i))

open AlgebraicGeometry.Scheme.Modules Langlands.AlgebraicGeometry.Modules.QuasicoherentLocal

private theorem differentials_qc {X S : Scheme} [IsAffine S] (f : X ⟶ S) :
    (relativeDifferentials f).IsQuasicoherent := by
  apply IsAffineLocallyQuasicoherent.isQuasicoherent
  intro V hV
  have h : V ≤ f ⁻¹ᵁ ⊤ := le_top
  let := (f.appLE ⊤ V h).hom.toAlgebra
  let := relativeDifferentialsSpecMapIsIso Γ(S, ⊤) Γ(X, V)
  let e := (restrictFunctorIsoPullback hV.fromSpec).app (relativeDifferentials f) ≪≫
    asIso (relativeDifferentialsAffineChartSquareMap f (isAffineOpen_top S) hV h) ≪≫
    (asIso (relativeDifferentialsSpecMap Γ(S, ⊤) Γ(X, V))).symm
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso e.symm inferInstance

open Langlands.Scheme.Modules

private theorem dualEval_bijective {S : Scheme} [Subsingleton S] (s : S) (M : S.Modules) :
    Function.Bijective (dualEval M ⊤) := by
  classical
  let N := Langlands.SchemeModule.structureModule S
  let E := localHomTopEquiv M N
  constructor
  · intro x y h
    apply E.injective
    apply AlgebraicGeometry.Scheme.Modules.hom_ext
    intro U
    ext z
    by_cases hs : s ∈ U
    · obtain rfl := eq_top_of_mem s hs
      exact LinearMap.congr_fun h z
    · have := subsingleton_of_notMem s hs
      exact Subsingleton.elim (α := Γ(S, U)) _ _
  · intro d
    let a (U : S.Opens) : M.val.obj (.op U) ⟶ N.val.obj (.op U) :=
      if h : U = ⊤ then h.symm ▸ (ModuleCat.ofHom d : M.val.obj (.op ⊤) ⟶ N.val.obj (.op ⊤)) else 0
    let φ : M ⟶ N := { val := {
      app := fun V => a V.unop
      naturality := by
        intro V W i
        ext z
        by_cases hs : s ∈ W.unop
        · have hv : V.unop = ⊤ := eq_top_of_mem s (leOfHom i.unop hs)
          have hw := eq_top_of_mem s hs
          obtain ⟨V⟩ := V
          obtain ⟨W⟩ := W
          change V = ⊤ at hv
          change W = ⊤ at hw
          subst V W
          rw [Subsingleton.elim i (𝟙 _)]
          simp
        · have := subsingleton_of_notMem s hs
          exact Subsingleton.elim (α := Γ(S, W.unop)) _ _ } }
    refine ⟨E.symm φ, ?_⟩
    ext z
    change a ⊤ z = d z
    simp [a]
    rfl

attribute [local instance] IdentityJet.sectionAlgebra IdentityCotangent.augmentationAlgebra

private def cotangentEquiv (G : GroupScheme (Spec (.of k))) [IsFinite G.X.hom] :
    Γ(G.cotangentAtIdentity, ⊤) ≃ₗ[Γ(Spec (.of k), ⊤)]
      (RingHom.ker (IdentityJet.augmentation G ⊤)).Cotangent := by
  let := differentials_qc G.X.hom
  let U : (Spec (.of k)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let := IdentityCotangent.augmentationAlgebra G U
  let := IdentityCotangent.augmentationScalarTower G U
  exact (IdentityCotangent.pullbackSectionsEquiv G U).symm.trans
    ((LinearEquiv.baseChange Γ(G.X.left, G.X.hom ⁻¹ᵁ U) Γ(Spec (.of k), U) _ _
      (IdentityCotangent.differentialSectionsEquiv G U)).trans
      (Algebra.AugmentationCotangent.cotangentEquivTensor
        Γ(Spec (.of k), U) Γ(G.X.left, G.X.hom ⁻¹ᵁ U)).symm)

/-- For a finite group scheme the augmentation cotangent space has the dimension of Lie. -/
theorem cotangent_finrank_eq_lie (G : GroupScheme (Spec (.of k))) [IsFinite G.X.hom] :
    Module.finrank Γ(Spec (.of k), ⊤) (RingHom.ker (IdentityJet.augmentation G ⊤)).Cotangent =
      Module.finrank Γ(Spec (.of k), ⊤) Γ(G.Lie, ⊤) := by
  let : Field Γ(Spec (.of k), ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
      (Field.toIsField k)).toField
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Module.Finite Γ(Spec (.of k), ⊤) Γ(G.X.left, G.X.hom ⁻¹ᵁ ⊤) :=
    G.X.hom.finite_app ⊤ (isAffineOpen_top _)
  have := Algebra.SectionJet.finite_cotangent_of_finiteType (IdentityJet.augmentation G ⊤)
  have := Module.Finite.equiv (cotangentEquiv G).symm
  let E := LinearEquiv.ofBijective _
    (dualEval_bijective (S := Spec (.of k)) (IsLocalRing.closedPoint k) G.cotangentAtIdentity)
  exact (cotangentEquiv G).symm.finrank_eq.trans (by
    unfold GroupScheme.Lie
    rw [E.finrank_eq, Module.finrank_linearMap, Module.finrank_self, mul_one])

end Langlands.AbelianScheme.FrobeniusLieRank
