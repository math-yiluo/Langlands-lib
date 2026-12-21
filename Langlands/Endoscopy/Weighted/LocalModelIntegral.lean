import Langlands.Endoscopy.Weighted.LocalLieFamily
import Langlands.Endoscopy.Weighted.LocalModelPrimitive

/-! # Integral normalization of the two local pinnings -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    (C : LocalLevi π ρ S)
local notation "K" => SeparableClosure F

private theorem mono_inclusion : Mono C.i.hom.hom := by
  let A := C.parabolics.chart 0
  have : IsClosedImmersion A.p.hom.hom.left := A.parabolic.isClosedSubgroup
  have : IsClosedImmersion A.l.hom.hom.left := A.levi.isClosedSubgroup
  have : Mono C.i.hom.hom.left := by
    rw [← A.inclusion]
    change Mono (A.l.hom.hom.left ≫ A.p.hom.hom.left)
    infer_instance
  exact Over.mono_of_mono_left _

/-- Given the integral common torus and quasi-split groups, normalize the two pinnings
in the same ambient model. All group schemes and supporting torus data stay fixed. -/
theorem exists_integral (hG : IsQuasiSplit C.G) (hM : IsQuasiSplit C.M)
    (hT : ∃ (T : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (j : T.toGrp ⟶ C.B.group),
      RelativeTorus.IsTorus T.toGrp ∧ IsClosedSubgroup j ∧
      IsMaximalTorus (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj T)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) ∧
      ∃ t : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj T ≅ C.P.torus,
        (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map j ≫ C.B.genericIso.hom =
          CommGroupScheme.groupHom t.hom ≫ C.P.inclusion ≫ C.i) :
    ∃ C' : LocalLevi π ρ S, IsQuasiSplit C'.G ∧ IsQuasiSplit C'.M ∧ C'.Integral := by
  have : Mono C.i.hom.hom := C.mono_inclusion
  obtain ⟨q, hq, hGprim⟩ := LocalModel.primitivePinning C.B C.smooth C.ambient
    (LinearMap.id : Additive (lieKernel C.G K) →ₗ[K] Additive (lieKernel C.G K))
    Function.injective_id (fun _ _ => rfl)
  obtain ⟨p, hp, hMprim⟩ := LocalModel.primitivePinning C.B C.smooth C.levi
    (Lie.targetMapLinear C.i K) (Lie.targetMapLinear_injective C.i K)
    (fun σ x => congrArg Additive.ofMul (lieKernelMap_target C.i σ.toAlgHom x.toMul))
  let Q : GaloisPinningData F K C.G := {C.Q with pinning := q}
  let P : GaloisPinningData F K C.M := {C.P with pinning := p}
  let A : LeviCoordinates Q.toSplitPinning D Set.univ :=
    ⟨C.A.weight, C.A.index, C.A.root, C.A.pairing⟩
  let L : LeviCoordinates P.toSplitPinning D S :=
    ⟨C.L.weight, C.L.index, C.L.root, C.L.pairing⟩
  let C' : LocalLevi π ρ S :=
    { C with
      Q := Q
      P := P
      atM := C.atM
      A := A
      L := L
      torus := C.torus
      commutes := C.commutes
      lattice := C.lattice
      closed := C.closed
      ambient := ⟨hq, C.ambient.action⟩
      levi := ⟨hp, C.levi.action⟩
      weylG := C.weylG
      weylM := C.weylM }
  exact ⟨C', hG, hM, hT, hGprim, hMprim⟩

end Langlands.Endoscopy.Weighted.LocalLevi
