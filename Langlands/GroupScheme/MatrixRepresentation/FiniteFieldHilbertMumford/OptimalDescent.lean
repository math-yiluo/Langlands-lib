import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.OptimalParabolic
import Langlands.GroupScheme.Absolute.FixedTorusDynamicGalois
import Langlands.GroupScheme.Absolute.ParabolicMaximalTorusProof
import Langlands.GroupScheme.Descent.GaloisInvariantParabolics
import Langlands.GroupScheme.Dynamic.PresentationComparison
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Descent of an optimal cocharacter through its common parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.GroupScheme

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L] [IsSepClosed L]
  {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "Upper" => Spec (CommRingCat.of L)
local notation "Base" => algebraBaseMap k L
local notation "F" => GroupScheme.baseChange Base
local notation "Gₗ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k L)) G

/-- A nonempty Galois-stable family of cocharacters descends a member when it
is stable under conjugation by the individual dynamic parabolics and has at
most one member in each maximal torus. -/
theorem exists_cocharacter_baseChange_mem_of_optimal_properties
    (hG : IsConnectedReductive G) (Ω : Set ((Gm Upper).toGrp ⟶ Gₗ))
    (hne : Ω.Nonempty)
    (hstable : ∀ χ ∈ Ω, ∀ p ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 Upper)),
      χ ≫ ((Gₗ).innerIso p).hom ∈ Ω)
    (hgal : ∀ χ ∈ Ω, ∀ σ : L ≃ₐ[k] L,
      transportCocharacter Base (galoisBaseMap k L σ) (galoisBaseMap_over k L σ) G χ ∈ Ω)
    (huniq : ∀ {T : CommGroupScheme Upper} (i : T.toGrp ⟶ Gₗ), IsMaximalTorus i →
      ∀ ν μ : cocharacterLattice T,
        CommGroupScheme.groupHom ν ≫ i ∈ Ω → CommGroupScheme.groupHom μ ≫ i ∈ Ω → ν = μ) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G, Dynamic.baseChangeCocharacter Base χ ∈ Ω := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  have hGL : IsConnectedReductive Gₗ := hG.baseChange_of_algebraicExtension
  let : IsAffineHom (Gₗ).X.hom := hGL.isAffineHom
  let : IsAffine (Gₗ).X.left := isAffine_of_isAffineHom (Gₗ).X.hom
  have hcommon {χ ψ : (Gm Upper).toGrp ⟶ Gₗ} (hχ : χ ∈ Ω) (hψ : ψ ∈ Ω) :
      Dynamic.parabolic χ = Dynamic.parabolic ψ :=
    parabolic_eq_of_common_torus_comparison hGL Ω hstable
      (fun i hi ν μ hν hμ => congrArg (fun ξ =>
        Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i)) (huniq i hi ν μ hν hμ)) hχ hψ
  obtain ⟨χ, hχ⟩ := hne
  let p := Dynamic.Affine.parabolicHom χ
  have hpRange : SubgroupFunctor.range p = Dynamic.parabolic χ :=
    (Dynamic.Affine.isRepresentedBy_parabolicHom χ).2
  have hp : IsParabolicSubgroup p :=
    isParabolicSubgroup_of_range_eq_dynamicParabolic hGL p
      (Dynamic.Affine.isClosedSubgroup_parabolicHom χ) χ hpRange
  have hinv (σ : L ≃ₐ[k] L) :
      SubgroupFunctor.range (radicalGaloisHom p σ) = SubgroupFunctor.range p := by
    let a := galoisBaseMap k L σ
    let ha : a ≫ Base = Base := galoisBaseMap_over k L σ
    change SubgroupFunctor.range ((GroupScheme.baseChange a).map p ≫
      (descentBaseChangeIso Base a ha G).hom) = SubgroupFunctor.range p
    rw [← SubgroupFunctor.descentTransport_range, hpRange,
      ← Dynamic.parabolic_transportCocharacter_eq_descentTransport]
    exact hcommon (hgal χ hχ σ) hχ
  let D := Descent.parabolicGaloisDescent hp hinv
  obtain ⟨T, j, f, hj, hf⟩ := parabolicMaximalTorus k G hG D.obj D.inclusion D.parabolic
  let TL := (CommGroupScheme.baseChange Base).obj T
  let jL : TL.toGrp ⟶ Gₗ := (F).map j
  have hjL : IsMaximalTorus jL := (maximalTorusBaseChange k L G T j hj.1 hj.2.1).mp hj
  let fL : TL.toGrp ⟶ Dynamic.Affine.parabolicScheme χ := (F).map f ≫ D.recoveryIso.hom
  have hfL : fL ≫ p = jL := by
    change (F).map f ≫ D.recoveryIso.hom ≫ p = (F).map j
    rw [← D.recovery, ← Functor.map_comp, hf]
  have hjL' := hjL.isMaximalSplitTorus (toriAreSplit_of_isSepClosed L TL.toGrp hjL.1)
  obtain ⟨g, hg, ν, hν⟩ :=
    exists_conjugate_cocharacter_in_parabolic_torus hGL χ hjL' fL hfL
  have hνΩ : CommGroupScheme.groupHom ν ≫ jL ∈ Ω := hν ▸ hstable χ hχ g hg
  have hfix (σ : L ≃ₐ[k] L) : cocharacterLattice.galoisRepresentation k L T σ ν = ν := by
    apply huniq jL hjL _ _ _ hνΩ
    change CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation k L T σ ν) ≫
      (F).map j ∈ Ω
    rw [cocharacterLattice.galoisRepresentation_apply, cocharacterLattice.groupHom_transport_comp]
    exact hgal _ hνΩ σ
  let : IsClosedImmersion j.hom.hom.left := hj.2.1
  let : IsAffineHom T.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  obtain ⟨ν₀, hν₀⟩ := (galoisInvariantLattices k L T).2.2 ⟨ν, hfix⟩
  have hνbase : cocharacterLattice.baseChange Base T ν₀ = ν :=
    congrArg Subtype.val hν₀
  refine ⟨CommGroupScheme.groupHom ν₀ ≫ j, ?_⟩
  rw [Dynamic.baseChangeCocharacter_comp_hom]
  change ((Gm.baseChangeIso Base).inv ≫ (F).map (CommGroupScheme.groupHom ν₀)) ≫ (F).map j ∈ Ω
  rw [← cocharacterLattice.groupHom_baseChange, hνbase]
  exact hνΩ

end Langlands.GroupScheme
