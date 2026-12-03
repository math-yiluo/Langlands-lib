import Langlands.Covering.KazhdanPatterson.OrderOneParabolicFunctorsStatement
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.GeneralLinearLocalFieldModulusProof

/-! # The normalized parabolic functors in degree one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear ClosedSemidirect
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u v

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The degree-one cover and its ordinary counterpart have the same normalized parabolic
functors under transport by projection. -/
theorem orderOneParabolicFunctors : OrderOneParabolicFunctorsStatement.{u, v} := by
  intro F _ _ _ _ r σ D ε B
  let hn : ((1 : ℕ) : F) ≠ 0 := by simp
  let T := LocalFieldData.ofInstances F
  let F₀ := AllFieldBZ.LocalFieldPackage.ofField F
  let T₀ : F₀.TopologicalData := T
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace (GeneralLinear r F) := T.generalLinearLocallyCompactSpace r
  let : NonarchimedeanGroup (GeneralLinear r F) := T.generalLinearNonarchimedean r
  let := D.topology
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let C := kpParabolicTriple σ D hn B
  let χ := trivialRadicalCharacter C
  let e := orderOneCoverEquiv σ D
  have hP (x : σ.Extension) : x ∈ C.P ↔ e x ∈ B.parabolic F := Iff.rfl
  have hM (x : σ.Extension) : x ∈ C.M ↔ e x ∈ B.leviSubgroup F := Iff.rfl
  have hU (x : σ.Extension) : x ∈ C.U ↔ e x ∈ B.unipotentSubgroup F := by
    change x ∈ ((blockUnipotentSplitting B 1 hn (projection σ)
      (projection_surjective σ) σ.ker_projection_le_center
      (σ.ker_projection_pow 1 (fun a => Subtype.ext a.property))).default.val).range ↔ _
    let s := (blockUnipotentSplitting B 1 hn (projection σ) (projection_surjective σ)
      σ.ker_projection_le_center (σ.ker_projection_pow 1 (fun a => Subtype.ext a.property))).default
    constructor
    · rintro ⟨z, rfl⟩
      change projection σ (s.val z) ∈ _
      rw [s.property z]
      exact z.property
    · intro hx
      exact ⟨⟨e x, hx⟩, e.injective (s.property ⟨e x, hx⟩)⟩
  let pE := GroupTransport.subgroupEquiv e hP
  let mE := GroupTransport.subgroupEquiv e hM
  let l := orderOneLeviEquiv σ D B
  let uE := GroupTransport.subgroupEquiv e hU
  let rad := uE.toMulEquiv.trans (B.unipotentAmbientEquiv F).symm
  have hrad (z : C.U) : ((rad z : B.parabolic F) : GeneralLinear r F) = e z := by
    exact congrArg Subtype.val ((B.unipotentAmbientEquiv F).apply_symm_apply (uE z))
  have hlevi (m : C.M) : B.leviEmbedding F (l m) = e m :=
    congrArg Subtype.val ((B.leviEquiv F).apply_symm_apply (mE m))
  have hlevi' (m : B.Levi F) : e (l.symm m) = B.leviEmbedding F m := by
    rw [← hlevi (l.symm m), l.apply_symm_apply]
  have hprojection (p : C.P) : l (C.projection p) = B.leviProjection F (pE p) := by
    obtain ⟨⟨z, m⟩, rfl⟩ := C.combine_bijective.surjective p
    have hp : pE (C.combine z m) = (rad z : B.parabolic F) * B.leviInParabolic F (l m) := by
      apply Subtype.ext
      change e ((z : σ.Extension) * m) = ((rad z : B.parabolic F) : GeneralLinear r F) *
        B.leviEmbedding F (l m)
      rw [map_mul, hrad, hlevi]
    rw [C.projection_combine, hp, map_mul, B.leviProjection_section,
      show B.leviProjection F (rad z) = 1 from (rad z).property, one_mul]
  have hcompat := Parabolic.localFieldGeneralLinearModulusCompatibility F T r B
  have hmod (m : C.M) : C.modulus m = T₀.leviModulus B (l m) := by
    have h := GroupTransport.closedRestrictCharacter_transport e hU hM
      (B.isClosed_unipotentSubgroup F) C.closed_U
      B.generalSemidirectDecomposition.levi_le_normalizer C.normalizes m
    exact h.trans (congrArg (fun δ : B.parabolic F →* ℝ≥0ˣ =>
      δ (B.leviAsParabolic F (mE m))) hcompat)
  have hhalf (m : C.M) : (C.halfModulus m : ℂ) = (T₀.leviHalfModulus B (l m) : ℂ) := by
    rw [C.halfModulus_apply, T₀.leviHalfModulus_apply, hmod]
  constructor
  · refine ⟨NatIso.ofComponents (fun A => ?_) (fun f => ?_)⟩
    · let A₀ := (orderOneLeviToLinear σ D B ε).obj A
      refine SmoothRep.mkIso (Induction.precomposeSmoothInducedGroupEquiv e.symm
        pE.symm.toMulEquiv (fun _ => rfl) (fun p => ?_))
      have hp := hprojection (pE.symm p)
      rw [pE.apply_symm_apply] at hp
      apply LinearMap.ext
      intro a
      change ((χ.inflation (pE.symm p) : ℂ) *
          (C.halfModulus (C.projection (pE.symm p)) : ℂ)) •
          A.obj.representation (C.projection (pE.symm p)) a =
        (T₀.leviHalfModulus B (B.leviProjection F p) : ℂ) •
          A.obj.representation (l.symm (B.leviProjection F p)) a
      rw [show χ.inflation (pE.symm p) = 1 from rfl, Units.val_one, one_mul,
        hhalf, ← hp, l.symm_apply_apply]
    · apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro f₀
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rfl
  · refine ⟨NatIso.ofComponents (fun A => ?_) (fun f => ?_)⟩
    · let A₀ := (orderOneToLinear σ D ε).obj A
      let ρ := A.obj.representation
      let ρ₀ := A₀.representation
      let ρP := ρ₀.comp (B.parabolic F).subtype
      let t := Jacquet.Localization.transportEquiv ρ ρP C.U (B.unipotentRadical F)
        1 1 rad (LinearEquiv.refl ℂ A.obj) (fun z a => by
          change ρ z a = ρ (e.symm ((rad z : B.parabolic F) : GeneralLinear r F)) a
          rw [hrad, e.symm_apply_apply]) (fun _ => rfl)
      let untwist := (Jacquet.Localization.trivialEquiv ρP (B.unipotentRadical F) ⊤
        B.top_le_normalizer_unipotentRadical).toLinearEquiv
      let q := t.trans untwist
      refine SmoothRep.mkIso (Representation.Equiv.mk q (fun m => ?_))
      apply Jacquet.Localization.hom_ext
      ext a
      have hq (b : A.obj) : q (Jacquet.Localization.mk ρ C.U 1 b) = B.jacquetMk ρ₀ b := rfl
      let m' : C.M := l.symm m
      change q ((C.inverseHalfModulus m' : ℂ) •
        Jacquet.Localization.mk ρ C.U 1 (ρ m' a)) =
          T₀.normalizedJacquet B ρ₀ m (q (Jacquet.Localization.mk ρ C.U 1 a))
      have hm : (m' : σ.Extension) = e.symm (B.leviEmbedding F m) :=
        e.symm_apply_apply m' |>.symm.trans (congrArg e.symm (hlevi' m))
      rw [hq, map_smul, hq, C.inverseHalfModulus_apply, hmod,
        show l m' = m from l.apply_symm_apply m, hm]
      exact (T₀.normalizedJacquet_mk B ρ₀ m a).symm
    · apply ObjectProperty.hom_ext
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply Jacquet.Localization.hom_ext
      ext a
      rfl

end Langlands.KazhdanPatterson
