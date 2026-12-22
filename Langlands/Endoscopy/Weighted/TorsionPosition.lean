import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinate
import Langlands.Endoscopy.Weighted.DiagramWeylLang
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsionProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Moving an endoscopic torsion point into the unramified unit group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme LocalGalois.Separable CharZeroLocalField UnramifiedUnitLangProof

namespace TorsionPosition
section Groups
variable {G Γ : Type*} [Group G] [Group Γ] [MulDistribMulAction Γ G]

private theorem conj_mul (g h a : G) :
    MulAut.conj (g * h) a = MulAut.conj g (MulAut.conj h a) := by
  rw [map_mul]; rfl

private theorem smul_conj (σ : Γ) (g a : G) :
    σ • MulAut.conj g a = MulAut.conj (σ • g) (σ • a) := by
  simp only [MulAut.conj_apply, smul_mul', smul_inv']

private theorem map_eq_smul {S U : Subgroup G}
    (hs : ∀ (σ : Γ) a, a ∈ S → σ • a ∈ S) (hu : ∀ (σ : Γ) a, a ∈ U → σ • a ∈ U)
    {y : G} (hy : S.map (MulAut.conj y).toMonoidHom = U) (σ : Γ) :
    S.map (MulAut.conj (σ • y)).toMonoidHom = U := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    have h : MulAut.conj y (σ⁻¹ • b) ∈ U := hy ▸ Subgroup.mem_map.mpr ⟨_, hs _ _ hb, rfl⟩
    change MulAut.conj (σ • y) b ∈ U
    simpa only [smul_conj, smul_inv_smul] using hu σ _ h
  · intro ha
    obtain ⟨b, hb, he⟩ := Subgroup.mem_map.mp (hy.symm ▸ hu σ⁻¹ _ ha : σ⁻¹ • a ∈
      S.map (MulAut.conj y).toMonoidHom)
    change MulAut.conj y b = _ at he
    refine ⟨σ • b, hs _ _ hb, ?_⟩
    change MulAut.conj (σ • y) (σ • b) = _
    rw [← smul_conj, he, smul_inv_smul]

private theorem normalizes {S U : Subgroup G} {y z : G}
    (hy : S.map (MulAut.conj y).toMonoidHom = U)
    (hz : S.map (MulAut.conj z).toMonoidHom = U) :
    U.map (MulAut.conj (y * z⁻¹)).toMonoidHom = U := by
  calc
    _ = (S.map (MulAut.conj z).toMonoidHom).map
        (MulAut.conj (y * z⁻¹)).toMonoidHom := by rw [hz]
    _ = S.map (MulAut.conj y).toMonoidHom := by
      rw [Subgroup.map_map]
      congr 1
      ext a
      change MulAut.conj (y * z⁻¹) (MulAut.conj z a) = _
      rw [← conj_mul, inv_mul_cancel_right]; rfl
    _ = U := hy

private def equalOn (S : Subgroup G) (hs : ∀ (σ : Γ) a, a ∈ S → σ • a ∈ S)
    (x : G) : Subgroup Γ where
  carrier := {σ | ∀ a ∈ S, MulAut.conj (σ • x) a = MulAut.conj x a}
  one_mem' := by intro a _; rw [one_smul]
  mul_mem' := by
    intro σ τ hσ hτ a ha
    have h := congrArg (σ • ·) (hτ _ (hs σ⁻¹ a ha))
    rw [smul_conj, smul_conj, smul_inv_smul] at h
    rw [mul_smul, h, hσ a ha]
  inv_mem' := by
    intro σ hσ a ha
    have h := congrArg (σ⁻¹ • ·) (hσ _ (hs σ a ha))
    rw [smul_conj, smul_conj, inv_smul_smul, inv_smul_smul] at h
    exact h.symm

private theorem correct {S U : Subgroup G} {y g : G} (σ : Γ)
    (hs : ∀ (τ : Γ) a, a ∈ S → τ • a ∈ S)
    (hy : S.map (MulAut.conj (σ • y)).toMonoidHom = U)
    (hg : ∀ a ∈ U, MulAut.conj (g * (σ • g)⁻¹) a = MulAut.conj (y * (σ • y)⁻¹) a) :
    σ ∈ equalOn S hs (g⁻¹ * y) := by
  intro a ha
  have h := hg (MulAut.conj (σ • y) a) (hy ▸ Subgroup.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [← conj_mul, ← conj_mul, inv_mul_cancel_right, mul_assoc] at h
  apply (MulAut.conj g).injective
  rw [smul_mul', smul_inv', ← conj_mul, ← conj_mul, mul_inv_cancel_left]
  exact h

end Groups
end TorsionPosition

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- A maximal torus containing the torsion point, carried to the reference
one by a conjugator over the maximal unramified extension. -/
structure TorsionPosition (D : DiagramReference F) (eps : D.H.affinePoints 𝔸) where
  S : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ D.H
  maximal : IsMaximalTorus s
  mem : eps ∈ (affinePointsTarget S.toGrp s 𝔸).range
  y : D.H.affinePoints 𝔸
  field : y ∈ (D.H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range
  align : (affinePointsTarget S.toGrp s 𝔸).range.map (MulAut.conj y).toMonoidHom =
    (affinePointsTarget D.U.toGrp D.u 𝔸).range

namespace TorsionPosition

private theorem stable {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ D.H)
    (σ : Γ) (a : D.H.affinePoints 𝔸) (ha : a ∈ (affinePointsTarget T.toGrp t 𝔸).range) :
    σ • a ∈ (affinePointsTarget T.toGrp t 𝔸).range := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨σ • b, (DFunLike.congr_fun
    (affinePointsTarget_naturality T.toGrp t (CommAlgCat.ofHom σ.toAlgHom)) b).symm⟩

private theorem approx (x : D.H.affinePoints 𝔸)
    (hx : x ∈ (D.H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range)
    (τ : Γ) : ∃ n : ℤ, diagramFrobenius F ^ n • x = τ • x := by
  have : IsAffineHom D.H.X.hom := D.redH.isAffineHom
  have : IsAffine D.H.X.left := isAffine_of_isAffineHom D.H.X.hom
  have : Smooth D.H.X.hom := D.redH.smooth
  obtain ⟨x', rfl⟩ := hx
  obtain ⟨E, hfin, _, hE, xE, he⟩ := GaloisPoint.exists_finiteUnramified_definition D.H x'
  obtain ⟨n, hn⟩ := exists_zpow_eq_on _ (exists_fixedField_arithmeticFrobenius F).choose_spec.1 hE τ
  refine ⟨n, smul_eq_smul_of_definedOver (E := E) ?_ hn⟩
  intro a
  rw [coordinates_affinePointMap, ← he, coordinates_affinePointMap]
  exact (GaloisPoint.coordinates F D.H E xE a).property

private theorem reference_unit {eps : D.H.affinePoints 𝔸} (P : TorsionPosition D eps)
    (ht : DiagramTorsion (residueChar F) eps) :
    MulAut.conj P.y eps ∈ unramifiedUnit D.N := by
  have h : MulAut.conj P.y eps ∈ (affinePointsTarget D.U.toGrp D.u 𝔸).range :=
    P.align ▸ Subgroup.mem_map.mpr ⟨_, P.mem, rfl⟩
  obtain ⟨a, ha⟩ := h
  obtain ⟨n, hn, hpn, he⟩ := ht
  have : Mono D.u.hom.hom := D.maxU.2.1.mono_overHom
  have hpow : a ^ n = 1 := by
    apply (cancel_mono D.u.hom.hom).mp
    change affinePointsTarget D.U.toGrp D.u 𝔸 (a ^ n) = affinePointsTarget D.U.toGrp D.u 𝔸 1
    rw [map_pow, ha, ← map_pow, he, map_one, map_one]
  have hu := unramifiedCentralTorsion F D.U.toGrp D.maxU.1.isConnectedReductive_of_fieldSplitting
    D.W D.modelU.1 a (Subgroup.mem_center_iff.mpr fun x => mul_comm' x a) n hn hpn hpow
  rw [D.modelU.2.2.2, Subgroup.mem_comap, ha] at hu
  exact hu

/-- An unramified change of position whose Galois discrepancies centralize
all geometric points of the original maximal torus. -/
structure Transport {eps : D.H.affinePoints 𝔸} (P : TorsionPosition D eps) where
  x : D.H.affinePoints 𝔸
  field : x ∈ (D.H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range
  unit : MulAut.conj x eps ∈ unramifiedUnit D.N
  defect : ∀ σ : Γ, x⁻¹ * (σ • x) ∈ Subgroup.centralizer
    (affinePointsTarget P.S.toGrp P.s 𝔸).range

/-- Correct the action on the torus by solving the Weyl equation on the
reference hyperspecial subgroup, then extend from Frobenius to all of Galois. -/
theorem integral {eps : D.H.affinePoints 𝔸} (P : TorsionPosition D eps)
    (hw : DiagramWeylLangStatement.{0}) (ht : DiagramTorsion (residueChar F) eps) :
    Nonempty P.Transport := by
  let σ := diagramFrobenius F
  have hσ := map_eq_smul (stable P.s) (stable D.u) P.align σ
  obtain ⟨g, hg, h⟩ := hw F D.H D.redH D.N D.redN D.U D.u D.maxU D.W D.modelU _
    (normalizes P.align hσ)
  let x := g⁻¹ * P.y
  have hx : x ∈ (D.H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range := by
    refine Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) P.field
    obtain ⟨b, -, rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨_, rfl⟩
  refine ⟨x, hx, ?_, ?_⟩
  · rw [show x = g⁻¹ * P.y from rfl, conj_mul, MulAut.conj_apply]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) (P.reference_unit ht))
      (by simpa only [inv_inv] using hg)
  · intro τ a ha
    obtain ⟨n, hn⟩ := approx x hx τ
    have hf := (equalOn _ (stable P.s) x).zpow_mem (correct σ (stable P.s) hσ h) n
    have he : MulAut.conj (σ ^ n • x) a = MulAut.conj x a := hf a ha
    rw [hn] at he
    have hh := congrArg (MulAut.conj x⁻¹) he
    rw [← conj_mul, ← conj_mul, inv_mul_cancel, map_one] at hh
    change (x⁻¹ * (τ • x)) * a * (x⁻¹ * (τ • x))⁻¹ = a at hh
    exact ((mul_inv_eq_iff_eq_mul).mp hh).symm

/-- The translated torsion point has the same endoscopic Galois law. -/
theorem Transport.rational {eps : D.H.affinePoints 𝔸} {P : TorsionPosition D eps}
    (R : P.Transport) {Z : DiagramCentralCocycle D}
    (hr : Z.RationalH eps) : Z.RationalH (MulAut.conj R.x eps) := by
  intro σ
  have hc := R.defect σ eps P.mem
  have he : MulAut.conj (R.x⁻¹ * (σ • R.x)) eps = eps := by
    rw [MulAut.conj_apply, hc.symm, mul_inv_cancel_right]
  have hf := congrArg (MulAut.conj R.x) he
  rw [← conj_mul, mul_inv_cancel_left] at hf
  rw [smul_conj, hr, map_mul, hf, MulAut.conj_apply,
    Subgroup.mem_center_iff.mp (Z.centerH σ), mul_inv_cancel_right]

end TorsionPosition
end Langlands.Endoscopy.Weighted.Unramified
