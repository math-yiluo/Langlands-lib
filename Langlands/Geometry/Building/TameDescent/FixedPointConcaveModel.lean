import Langlands.Geometry.Building.KPConcaveMoyPrasadModelExistence
import Langlands.Geometry.Building.TameDescent.FixedPointModel
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # The finite concave depth model clause of fixed-point descent -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

section Pullback

variable {k : Type u} [Field k]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : T.toGrp ⟶ H}
  (q : S ⟶ T) (hq : ∀ b ∈ relativeRoots j, q ≫ b ∈ relativeRoots i)

include hq in
/-- Character restriction takes roots and zero to roots and zero. -/
theorem restrict_mem_relativeRoots_union_zero {b : characterLattice T}
    (hb : b ∈ relativeRoots j ∪ {0}) :
    q ≫ b ∈ relativeRoots i ∪ {0} := by
  rcases hb with hb | hb
  · exact Or.inl (hq b hb)
  · have hb' : b = 0 := hb
    subst b
    exact Or.inr ((characterLattice.precompose q).map_zero)

include hq in
/-- Concavity is preserved by additive restriction taking roots to roots. -/
theorem KPApartmentData.IsDepthConcave.pullback {f : characterLattice S → DepthIndex}
    (hf : KPApartmentData.IsDepthConcave (i := i) f) :
    KPApartmentData.IsDepthConcave (i := j) (fun b => f (q ≫ b)) := by
  intro b hb b' hb' hsum
  have h := restrict_mem_relativeRoots_union_zero q hq hsum
  change characterLattice.precompose q (b + b') ∈ relativeRoots i ∪ {0} at h
  rw [map_add] at h
  change f (characterLattice.precompose q (b + b')) ≤
    f (characterLattice.precompose q b) + f (characterLattice.precompose q b')
  rw [map_add]
  exact hf _ (restrict_mem_relativeRoots_union_zero q hq hb)
    _ (restrict_mem_relativeRoots_union_zero q hq hb') h

end Pullback

namespace MaximalUnramified

/-- Smooth ambient models at finite concave depths and descent on generic
points give the model clause of KP Proposition 12.8.5. -/
def FixedPointConcaveModelStatement : Prop :=
  UnramifiedConcaveModelExistenceStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (Θ : Type u) [Group Θ] [Finite Θ] [IsCyclic Θ],
    ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (c : G ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (BG : BuildingData F G) (BH : BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
      (h : rationalPoints H) (q : BG.S ⟶ BH.S)
      (f : characterLattice BG.S → DepthIndex) (y : BH.Apartment)
      (P : Subgroup (rationalPoints G)),
      (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
      KPApartmentData.IsDepthConcave (i := BG.i) f →
      (∀ b ∈ relativeRoots BG.i ∪ {0}, f b ≠ ⊤) →
      let Y := (BH.depthMoyPrasad hZH y (fun b => f (q ≫ b))).map
        (MulAut.conj h).toMonoidHom
      IsFixedPointDescent F θ c P Y → HasFixedPointModel F θ c P Y

theorem fixedPointConcaveModel : FixedPointConcaveModelStatement.{u} := by
  intro hmodel F _ _ _ _ G H _ _ Θ _ _ _ hn θ c hc BG BH hZH h q f y P hq hf hfinite
  dsimp only
  intro hdesc
  obtain ⟨M, hMs, hM⟩ := hmodel F H BH hZH y (fun b => f (q ≫ b))
    (hf.pullback q hq) (fun b hb => hfinite _ (restrict_mem_relativeRoots_union_zero q hq hb))
  let N : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) H :=
    { M with genericIso := M.genericIso ≪≫ H.innerIso h }
  let e : M.Iso N (H.innerIso h) :=
    ⟨Iso.refl _, by simp [N]⟩
  apply stableSubgroupFixedModel F G H Θ hn θ c hc P _ hdesc
  refine ⟨N, hMs, ?_⟩
  rw [← e.map_integralPoints, hM, rationalPoints_map_innerIso]

end MaximalUnramified

end Langlands.Geometry.Building
