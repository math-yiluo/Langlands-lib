import Langlands.Representation.RealReductive.VoganCuspidalPresentation
import Langlands.Representation.RealReductive.VoganMixedCharacter

/-! # The compact character on the cuspidal inducing line -/

noncomputable section
namespace Langlands.RealReductive.VoganCharacterData.CuspidalPresentation
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {γ : VoganCharacterData R} {P : ParabolicPair R}
  (D : CuspidalPresentation.{u,v,w} γ P)

/-- The Levi compact group of the theta-stable parabolic is the compact Cartan
inside the zero Levi. -/
def localCartanEquiv : D.borel.levi.group.maximalCompact ≃* D.cartan.compactSubgroup := by
  let f : D.borel.levi.group.maximalCompact →* D.cartan.compactSubgroup :=
    { toFun := fun k => ⟨k.val.val,by rw [← D.normalizer]; exact k.val.prop⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg
    (fun t : D.cartan.compactSubgroup => (t : P.zeroLeviSubgroup)) h)),?_⟩
  rintro ⟨t,ht⟩
  have hn : t ∈ P.zeroLevi.complexLieNormalizer D.borel.lie := D.normalizer.symm ▸ ht
  exact ⟨⟨⟨t,hn⟩,(D.borel.levi.mem_maximalCompact _).mpr ht.2⟩,rfl⟩

/-- Inclusion of the compact Cartan of the zero Levi onto the original compact factor. -/
def ambientCartanEquiv : D.cartan.compactSubgroup ≃* γ.cartan.compactSubgroup := by
  let f : D.cartan.compactSubgroup →* γ.cartan.compactSubgroup :=
    { toFun := fun t => ⟨t.val.val,by rw [← D.compactGroup]; exact ⟨_,t.prop,rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg
    (fun t : γ.cartan.compactSubgroup => (t : G)) h)),?_⟩
  rintro ⟨t,ht⟩
  rw [← D.compactGroup] at ht
  obtain ⟨y,hy,rfl⟩ := ht
  exact ⟨⟨y,hy⟩,rfl⟩

/-- Identification of the compact group of the inducing pair with the original compact Cartan. -/
def compactCartanEquiv : D.borel.levi.group.maximalCompact ≃* γ.cartan.compactSubgroup :=
  D.localCartanEquiv.trans D.ambientCartanEquiv

theorem compactCartanEquiv_apply (k : D.borel.levi.group.maximalCompact) :
    (D.compactCartanEquiv k : G) = ((P.cuspidalMap D.borel).groupHom k : G) := rfl

theorem compactCharacter_eq (k : D.borel.levi.group.maximalCompact) :
    (γ.compactCharacter (D.compactCartanEquiv k) : ℂ) =
      (D.twist (D.localCartanEquiv k) : ℂ) * D.borel.transferDeterminant k := by
  obtain ⟨stable,he,_⟩ := D.twisted
  rw [← D.character_eq (D.localCartanEquiv k) (D.compactCartanEquiv k) rfl,he]
  rfl

/-- Character of the line after twisting by the full nilradical determinant. -/
def cuspidalCharacter : D.borel.levi.group.maximalCompact →* ℂˣ :=
  (LinearMap.det.comp D.borel.nilAction).toHomUnits * D.twist.comp D.localCartanEquiv.toMonoidHom

theorem cuspidalCharacter_eq (k : D.borel.levi.group.maximalCompact) :
    (D.cuspidalCharacter k : ℂ) = (γ.compactCharacter (D.compactCartanEquiv k) : ℂ) *
      LinearMap.det (D.borel.compactNilAction k) := by
  change LinearMap.det (D.borel.nilAction k) * (D.twist (D.localCartanEquiv k) : ℂ) = _
  rw [D.borel.det_nilAction, D.compactCharacter_eq]
  ring

variable (ν : P.ComplexDual)

/-- Coordinates on the line with the determinant and real normalization twists. -/
def inputEquiv : (P.cuspidalInput ν D.borel D.line).Space ≃ₗ[ℂ] ℂ := D.coord

theorem cuspidalInput_group (k : D.borel.levi.group.maximalCompact)
    (x : (P.cuspidalInput ν D.borel D.line).Space) :
    (P.cuspidalInput ν D.borel D.line).groupAction k x = (D.cuspidalCharacter k : ℂ) • x := by
  change D.line.Space at x
  apply D.coord.injective
  change D.coord (LinearMap.det (D.borel.nilAction k) • D.line.groupAction k x) =
    D.coord ((LinearMap.det (D.borel.nilAction k) * (D.twist (D.localCartanEquiv k) : ℂ)) • x)
  rw [map_smul,map_smul,D.action k (D.localCartanEquiv k) rfl,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem inputEquiv_group (k : D.borel.levi.group.maximalCompact)
    (x : (P.cuspidalInput ν D.borel D.line).Space) :
    D.inputEquiv ν ((P.cuspidalInput ν D.borel D.line).groupAction k x) =
      (γ.compactCharacter (D.compactCartanEquiv k) : ℂ) *
        LinearMap.det (D.borel.compactNilAction k) * D.inputEquiv ν x := by
  rw [D.cuspidalInput_group, map_smul, smul_eq_mul, D.cuspidalCharacter_eq]

end Langlands.RealReductive.VoganCharacterData.CuspidalPresentation
