import Langlands.Endoscopy.Weighted.FacetNormalizerCocycle

/-! # Symmetry and change of chart for paired normalizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'

namespace Chart

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart S P}

local notation "K" => SeparableClosure F
variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
  {Q : TameGrading B'} {E : Chart S Q}

local notation "K'" => SeparableClosure L

variable {z g : GeometricLie.Points (SeparableClosure F) C.G}
  {z' g' : GeometricLie.Points (SeparableClosure L) E.G}

/-- Exchanging the charts preserves the common word. -/
theorem PairedNormalizers.symm (h : C.PairedNormalizers E z z') : E.PairedNormalizers C z' z := by
  obtain ⟨t, t', l, n, n', hz, hz', hl, ht⟩ := h
  refine ⟨t', t, l, n', n, hz', hz, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, c', x, y, hc, hc', hx, hy, hv, hr⟩ := hl a ha
    exact ⟨c', c, y, x, hc', hc, hy, hx, hv.symm, fun r hy hx => (hr r hx hy).symm⟩
  · intro χ
    obtain ⟨x, y, hx, hy, hv, hr⟩ := ht χ
    exact ⟨y, x, hy, hx, hv.symm, fun r hy hx => (hr r hx hy).symm⟩

/-- Transporter pairing is symmetric in the ground fields. -/
theorem PairedTransporters.symm (h : C.PairedTransporters E g g') :
    E.PairedTransporters C g' g := by
  refine ⟨h.2.1, h.1, fun τ σ' σ h' hσ => ?_⟩
  exact PairedNormalizers.symm (C := C) (E := E) (z := g⁻¹ * (σ • g))
    (z' := g'⁻¹ * (σ' • g')) (h.2.2 τ σ σ' hσ h')

private theorem conj_conj {G : Type*} [Group G] (g h x : G) :
    MulAut.conj g (h * x * h⁻¹) = (g * h) * x * (g * h)⁻¹ := by
  rw [MulAut.conj_apply, mul_inv_rev]
  simp only [mul_assoc]

private theorem lift_rechart {a : S} {c : Kˣ} (hz : C.IsRootLift a c z)
    (g : GeometricLie.Points K C.G) : (C.rechart g).IsRootLift a c (MulAut.conj g z) := by
  obtain ⟨x, y, hx, hy, hxy, hc, he⟩ := hz
  refine ⟨x, y, hx, hy, hxy, hc, ?_⟩
  rw [he]
  exact conj_conj g C.g _

private theorem word_rechart (g : GeometricLie.Points K C.G)
    (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (l : List S)
    (n : S → GeometricLie.Points K C.G) :
    MulAut.conj g (C.point t * (l.map n).prod) =
      (show GeometricLie.Points K C.G from (C.rechart g).point t) * (l.map (MulAut.conj g ∘ n)).prod := by
  rw [map_mul, map_list_prod, List.map_map, C.rechart_point, MulAut.conj_apply]

/-- Each chart may be conjugated separately, with the same graded witnesses. -/
theorem PairedNormalizers.rechart (h : C.PairedNormalizers E z z')
    (g : GeometricLie.Points K C.G) (g' : GeometricLie.Points K' E.G) :
    (C.rechart g).PairedNormalizers (E.rechart g') (MulAut.conj g z) (MulAut.conj g' z') := by
  obtain ⟨t, t', l, n, n', hz, hz', hl, ht⟩ := h
  refine ⟨t, t', l, MulAut.conj g ∘ n, MulAut.conj g' ∘ n', ?_, ?_, ?_, ht⟩
  · exact (congrArg (MulAut.conj g) hz).trans (word_rechart g t l n)
  · exact (congrArg (MulAut.conj g') hz').trans (word_rechart g' t' l n')
  · intro a ha
    obtain ⟨c, c', x, y, hc, hc', hx, hy, hxy⟩ := hl a ha
    exact ⟨c, c', x, y, lift_rechart hc g, lift_rechart hc' g', hx, hy, hxy⟩

private theorem inverse_defect {G Γ : Type*} [Group G] [Group Γ] [MulDistribMulAction Γ G]
    (g : G) (σ : Γ) : MulAut.conj g (g⁻¹ * (σ • g))⁻¹ = (g⁻¹)⁻¹ * (σ • g⁻¹) := by
  rw [MulAut.conj_apply, smul_inv', mul_inv_rev, inv_inv]
  group

/-- Inverse values in the old charts give the coboundaries of the inverse
transporters in the new charts. -/
theorem pairedTransporters_inverse (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (hg' : ∀ σ' ∈ B'.tameField.fixingSubgroup, σ' • g' = g')
    (h : ∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L)),
      τ.RealizedBy B σ → τ.RealizedBy B' σ' →
      C.PairedNormalizers E (g⁻¹ * (σ • g))⁻¹ (g'⁻¹ * (σ' • g'))⁻¹) :
    (C.rechart g).PairedTransporters (E.rechart g') g⁻¹ g'⁻¹ := by
  refine ⟨fun σ hσ => (smul_inv' σ g).trans (congrArg Inv.inv (hg σ hσ)),
    fun σ' hσ' => (smul_inv' σ' g').trans (congrArg Inv.inv (hg' σ' hσ')), ?_⟩
  intro τ σ σ' hσ hσ'
  have hp := (h τ σ σ' hσ hσ').rechart g g'
  rw [inverse_defect, inverse_defect] at hp
  exact hp

end Chart
end Langlands.Endoscopy.Weighted.Facet
