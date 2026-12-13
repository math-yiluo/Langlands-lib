import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionFiltration
import Langlands.Representation.RealReductive.Vogan.ZuckermanInfinitesimalCharacter

/-! # A central splitting of coinduction along a filtered coefficient -/

noncomputable section

namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)
  (W₀ W : ModuleRep.{v, u, w} Q.parabolicPair) (i : W₀.Space →ₗ[ℂ] W.Space)
  (C₀ C : ModuleRep.{v, u, w} Q.intermediatePair)
  (ε₀ : C₀.Space →ₗ[ℂ] W₀.Space) (ε : C.Space →ₗ[ℂ] W.Space)
  (χ : R.envelopingCenter →ₐ[ℂ] ℂ)

/-- If central operators of target value one bring all parabolic Lie maps
into the given submodule, its coinduction splits off by a central operator
provided that the center acts on it by the target character. -/
def ThetaParabolicCoinductionSplitStatement : Prop :=
  R.IsInnerType → W₀.Intertwines W i → Function.Injective i →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W₀ C₀ ε₀ →
  ModuleRep.IsRightAdjointValue Q.coinductionMap W C ε →
  HasSpecifiedInfinitesimalCharacter R C₀.lieAction χ →
  CoinductionCenterLowers.{u,v,w,w} Q W.lieAction χ ⊤ (LinearMap.range i) →
  ∃ (z : R.envelopingCenter) (j : C₀.Space →ₗ[ℂ] C.Space) (q : C.Space →ₗ[ℂ] C₀.Space),
    χ z = 1 ∧ C₀.Intertwines C j ∧ C.Intertwines C₀ q ∧ ε.comp j = i.comp ε₀ ∧
      q.comp j = LinearMap.id ∧ j.comp q = lift ℂ C.lieAction z.val

theorem thetaParabolicCoinductionSplit :
    ThetaParabolicCoinductionSplitStatement Q W₀ W i C₀ C ε₀ ε χ := by
  intro hR hi hinj h₀ h hχ hlower
  obtain ⟨z, hz, hlow⟩ := hlower
  obtain ⟨j, hj, hjε⟩ := h₀.lift_intertwiner h hi
  let D := lift ℂ C.lieAction z.val
  have hD : C.Intertwines C D :=
    center_intertwines_of_restricted_adjoint C hR Q.levi.compactInclusion (fun _ _ => rfl) z
  have him := hlow C ε h.2.2.1 (fun _ => Submodule.mem_top)
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hinj)
  let a := l.comp (ε.comp D)
  have ha (x : C.Space) : i (a x) = ε (D x) := by
    obtain ⟨y, hy⟩ := him x
    change i y = ε (D x) at hy
    change i (l (ε (D x))) = ε (D x)
    rw [← hy, show l (i y) = y from LinearMap.congr_fun hl y]
  have hak (k : Q.levi.group.maximalCompact) (x : C.Space) :
      a (C.groupAction (Q.coinductionMap.groupHom k) x) = W₀.groupAction k (a x) := by
    apply hinj
    rw [ha, hi.1, ha, hD.1]
    exact h.2.1 k (D x)
  have hal (X : Q.lie) (x : C.Space) :
      a (C.lieAction (Q.coinductionMap.lieHom X) x) = W₀.lieAction X (a x) := by
    apply hinj
    rw [ha, hi.2, ha, hD.2]
    exact h.2.2.1 X (D x)
  obtain ⟨q, ⟨hq, hqε⟩, _⟩ := h₀.2.2.2 C a hak hal
  have hjq : j.comp q = D := by
    apply h.intertwiner_ext (hj.comp hq) hD
    rw [← LinearMap.comp_assoc, hjε, LinearMap.comp_assoc, hqε]
    exact LinearMap.ext ha
  refine ⟨z, j, q, hz, hj, hq, hjε, ?_, hjq⟩
  have hfix (x : C₀.Space) : D (j x) = j x := by
    have he := lift_apply_map_of_intertwines C₀.lieAction C.lieAction j
      (fun X y => hj.2 X y) z.val x
    rw [hχ z, hz, map_one, Module.End.one_apply] at he
    exact he.symm
  have hid : C₀.Intertwines C₀ LinearMap.id := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  apply h₀.intertwiner_ext (hq.comp hj) hid
  ext x
  apply hinj
  change (i.comp ε₀) (q (j x)) = (i.comp ε₀) x
  rw [← hjε, LinearMap.comp_apply, LinearMap.comp_apply,
    show j (q (j x)) = D (j x) from LinearMap.congr_fun hjq (j x), hfix]

#check ThetaParabolicCoinductionSplitStatement
end Langlands.RealReductive.VoganThetaParabolic
