import Langlands.Covering.KazhdanPatterson.KPLeviEulerProduct

/-! # Extending a parabolic coefficient by zero -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa Conductor
open scoped Classical

variable {F G Z P : Type} [Field F] [ValuativeRel F]
  [Group G] [Group Z] [Group P] {r k : ℕ} {m : Fin k → ℕ} {B C : Fin k → Type}
  [∀ i, Group (B i)] [∀ i, Group (C i)]
  (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)
  (N : ∀ i, CoverSphericalModel (ValuativeRel.valuation F) (m i) (B i) (C i))
  (d : (Σ i, Fin (m i + 1)) ≃ Fin (r+1))

/-- Right invariance and the block central character, without left
unipotent invariance. -/
def CoverSphericalModel.IsKPBlockFunction (f : G → ℂ) : Prop :=
  (∀ x (u : M.κ.range), f (x * u.val) = f x) ∧ ∀ z x, f (M.ζ z * x) = (M.χ z : ℂ) * f x

variable {M} in
theorem CoverSphericalModel.IsSemiSpherical.isKPBlockFunction {f : G → ℂ} (h : M.IsSemiSpherical f) :
    M.IsKPBlockFunction f := by
  refine ⟨?_,h.ζ_mul⟩
  rintro x ⟨_,u,rfl⟩
  exact h.mul_κ x u

/-- Simultaneous lifts in a parabolic. The maps to the block covers
allow a kernel in the ambient map, as in a central product. -/
structure KPLeviPresentation (G : Type) [Group G] (B : Fin k → Type) [∀ i, Group (B i)]
    (P : Type) [Group P] where
  j : P →* G
  b : ∀ i, P →* B i
  w : P →* ℂˣ

namespace KPLeviPresentation

variable (D : KPLeviPresentation G B P)

section
variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Compatibility of parabolic and block lifts with the levels, the centre,
the triangular generators and the normalized power translations. -/
structure Compatible : Prop where
  level : ∀ p, D.j p ∈ M.κ.range → ∃ z : ∀ i, C i,
    D.w p * ∏ i, (N i).χ (z i) = 1 ∧
    ∀ i, ∃ v : (N i).κ.range, D.b i p = (N i).ζ (z i) * v.val
  block : ∀ i (u : (N i).κ.range), ∃ p, D.j p ∈ M.κ.range ∧ D.w p = 1 ∧
    D.b i p = u.val ∧ ∀ l, l ≠ i → D.b l p = 1
  center : ∀ a, ∃ (p : P) (z : ∀ i, C i), D.j p = M.ζ a ∧
    D.w p * ∏ i, (N i).χ (z i) = M.χ a ∧ ∀ i, D.b i p = (N i).ζ (z i)
  unipotent : ∀ a, ∃ p, D.j p = M.nU a ∧ D.w p = 1 ∧ ∀ i, D.b i p ∈ (N i).nU.range
  diagonal : ∀ (a : Fin (r+1) → Fˣ) (ha : diagonalUnits a ∈ integralSubgroup
      (ValuativeRel.valuation F).integer r), ∃ p, D.j p = M.κ ⟨_,ha⟩ ∧ D.w p = 1 ∧
    ∀ i, ∃ (t : Fin (m i+1) → Fˣ) (ht : diagonalUnits t ∈ integralSubgroup
      (ValuativeRel.valuation F).integer (m i)), D.b i p = (N i).κ ⟨_,ht⟩
  power : ∀ i j, ∃ p, D.j p = M.t (kpLatticeBasis (d ⟨i,j⟩)) ∧
    D.w p = M.latticeModulus (kpLatticeBasis (d ⟨i,j⟩)) / (N i).latticeModulus (kpLatticeBasis j) ∧
    D.b i p = (N i).t (kpLatticeBasis j) ∧ ∀ l, l ≠ i → D.b l p = 1

end

/-- The union of the right level cosets meeting the parabolic image. -/
def cell : Set G := {g | ∃ p : P, ∃ u : M.κ.range, D.j p * u.val = g}

/-- Evaluation at parabolic translates and vanishing off their right cosets. -/
def IsProduct (Φ : G → ℂ) (φ : ∀ i, B i → ℂ) : Prop :=
  (∀ p (u : M.κ.range), Φ (D.j p * u.val) = (D.w p : ℂ) * ∏ i, φ i (D.b i p)) ∧
    ∀ g, g ∉ D.cell M → Φ g = 0

private def rep (g : G) : P :=
  if g = 1 then 1 else if h : g ∈ D.cell M then h.choose else 1

private def weight (g : G) : ℂ :=
  if g ∈ D.cell M then (D.w (D.rep M g) : ℂ) else 0

private def extend (f : ∀ i, B i → ℂ) (g : G) : ℂ :=
  D.weight M g * ∏ i, f i (D.b i (D.rep M g))

private theorem one_mem : (1 : G) ∈ D.cell M := ⟨1,1,by simp⟩

private theorem rep_spec {g : G} (h : g ∈ D.cell M) :
    ∃ u : M.κ.range, D.j (D.rep M g) * u.val = g := by
  by_cases hg : g = 1
  · exact ⟨1,by simp [rep,hg]⟩
  simpa only [rep, ite_eq_right hg, dite_eq_left h] using h.choose_spec

private theorem mem_mul (p : P) (g : G) : D.j p * g ∈ D.cell M ↔ g ∈ D.cell M := by
  constructor
  · rintro ⟨q,u,hq⟩
    exact ⟨p⁻¹*q,u,by rw [map_mul,map_inv,mul_assoc,hq,inv_mul_cancel_left]⟩
  · rintro ⟨q,u,rfl⟩
    exact ⟨p*q,u,by rw [map_mul,mul_assoc]⟩

private theorem mem_right (g : G) (u : M.κ.range) : g * u.val ∈ D.cell M ↔ g ∈ D.cell M := by
  constructor
  · rintro ⟨q,v,hq⟩
    exact ⟨q,v*u⁻¹,by rw [Subgroup.coe_mul,Subgroup.coe_inv,← mul_assoc,hq,mul_inv_cancel_right]⟩
  · rintro ⟨q,v,rfl⟩
    exact ⟨q,v*u,by rw [Subgroup.coe_mul,mul_assoc]⟩

variable {M N d D} {Φ : G → ℂ} {φ f : ∀ i, B i → ℂ}

private theorem IsProduct.eq_extend (h : D.IsProduct M Φ φ) : Φ = D.extend M φ := by
  funext g
  unfold extend weight
  split
  · rename_i hg
    obtain ⟨u,hu⟩ := D.rep_spec M hg
    exact (congrArg Φ hu.symm).trans (h.1 _ u)
  · rw [h.2 _ ‹_›, zero_mul]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem Compatible.level_value (h : D.Compatible M N d)
    (hf : ∀ i, (N i).IsKPBlockFunction (f i)) (p q : P) (hq : D.j q ∈ M.κ.range) :
    (D.w (p*q) : ℂ) * ∏ i, f i (D.b i (p*q)) = (D.w p : ℂ) * ∏ i, f i (D.b i p) := by
  obtain ⟨z,hz,hu⟩ := h.level q hq
  have he (i) : f i (D.b i (p*q)) = ((N i).χ (z i) : ℂ) * f i (D.b i p) := by
    obtain ⟨u,hu⟩ := hu i
    rw [map_mul,hu,← mul_assoc,← (N i).ζ_comm,(hf i).1,(hf i).2]
  simp only [he,Finset.prod_mul_distrib]
  rw [map_mul,Units.val_mul]
  have hz' := congrArg Units.val hz
  simp only [Units.val_mul, Units.coe_prod, Units.val_one] at hz'
  rw [mul_assoc,← mul_assoc (D.w q : ℂ), hz', one_mul]

private theorem Compatible.extend_isProduct (h : D.Compatible M N d)
    (hf : ∀ i, (N i).IsKPBlockFunction (f i)) : D.IsProduct M (D.extend M f) f := by
  constructor
  · intro p u
    let g := D.j p * u.val
    have hg : g ∈ D.cell M := ⟨p,u,rfl⟩
    obtain ⟨v,hv⟩ := D.rep_spec M hg
    have hk : D.j (p⁻¹ * D.rep M g) ∈ M.κ.range := by
      rw [map_mul,map_inv,← mul_inv_eq_iff_eq_mul.mpr hv.symm]
      change (D.j p)⁻¹ * (D.j p * u.val * v.val⁻¹) ∈ M.κ.range
      rw [mul_assoc, inv_mul_cancel_left]
      exact M.κ.range.mul_mem u.property (M.κ.range.inv_mem v.property)
    have he := h.level_value hf p _ hk
    rw [mul_inv_cancel_left] at he
    change D.extend M f g = _
    simpa only [extend,weight,ite_eq_left hg] using he
  · intro g hg
    simp [extend,weight,hg]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem IsProduct.right (h : D.IsProduct M Φ f) (g : G) (u : M.κ.range) : Φ (g * u.val) = Φ g := by
  by_cases hg : g ∈ D.cell M
  · obtain ⟨p,v,rfl⟩ := hg
    rw [mul_assoc,← Subgroup.coe_mul,h.1,h.1]
  · rw [h.2 _ (mt (D.mem_right M g u).mp hg), h.2 _ hg]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem IsProduct.left (h : D.IsProduct M Φ f) (p : P) (g : G) :
    Φ (D.j p * g) = (D.w p : ℂ) * (D.weight M g * ∏ i, f i (D.b i p * D.b i (D.rep M g))) := by
  by_cases hg : g ∈ D.cell M
  · obtain ⟨u,hu⟩ := D.rep_spec M hg
    have he : D.j p * g = D.j (p * D.rep M g) * u.val := by rw [map_mul,mul_assoc,hu]
    rw [he,h.1]
    simp only [map_mul,Units.val_mul,weight,ite_eq_left hg,mul_assoc]
  · simp only [h.2 _ (mt (D.mem_mul M p g).mp hg), weight, ite_eq_right hg, zero_mul, mul_zero]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem IsProduct.single (h : D.IsProduct M Φ f) (p : P) (i : Fin k)
    (hb : ∀ l, l ≠ i → D.b l p = 1) (g : G) :
    Φ (D.j p * g) = (D.w p : ℂ) * (D.weight M g *
      (∏ l ∈ Finset.univ.erase i, f l (D.b l (D.rep M g))) * f i (D.b i p * D.b i (D.rep M g))) := by
  rw [h.left p g, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc (D.weight M g)]
  congr 3
  exact Finset.prod_congr rfl fun l hl => by rw [hb l (Finset.mem_erase.mp hl).1,one_mul]

private theorem Compatible.semi (h : D.Compatible M N d) (hf : ∀ i, (N i).IsSemiSpherical (f i)) :
    M.IsSemiSpherical (D.extend M f) := by
  have hp := h.extend_isProduct fun i => (hf i).isKPBlockFunction
  constructor
  · intro a g
    obtain ⟨p,hp',hw,hb⟩ := h.unipotent a
    rw [← hp',hp.left,hw,Units.val_one,one_mul]
    refine congrArg (D.weight M g * ·) (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨u,hu⟩ := hb i
    rw [← hu,(hf i).nU_mul]
  · intro g k
    exact hp.right g ⟨_,k,rfl⟩
  · intro a g
    obtain ⟨p,z,hp',hw,hb⟩ := h.center a
    rw [← hp',hp.left,← hw,Units.val_mul,Units.coe_prod]
    have he (i) := (hf i).ζ_mul (z i) (D.b i (D.rep M g))
    simp only [hb,he,Finset.prod_mul_distrib,extend]
    ring
  · intro a ha g
    obtain ⟨p,hp',hw,hb⟩ := h.diagonal a ha
    rw [← hp',hp.left,hw,Units.val_one,one_mul]
    refine congrArg (D.weight M g * ·) (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨u,hu,he⟩ := hb i
    rw [he,(hf i).diag_mul]

/-- Values on parabolic lifts and vanishing off the indicated cosets
suffice for all the mixed product rules of `HasKPLeviProduct`. -/
theorem Compatible.hasKPLeviProduct (h : D.Compatible M N d) (hp : D.IsProduct M Φ φ)
    (hf : ∀ i, (N i).IsKPBlockFunction (φ i)) : M.HasKPLeviProduct N d Φ φ := by
  refine ⟨D.weight M,fun i g => D.b i (D.rep M g),?_,?_,hp.eq_extend,?_,?_⟩
  · simp [weight, D.one_mem M, rep]
  · intro i
    simp [rep]
  · intro f hmix
    have he := h.extend_isProduct (f := f) (by
      intro i
      rcases hmix i with hi|hi
      · exact hi.symm ▸ hf i
      · exact hi.isKPBlockFunction)
    refine ⟨he.right,?_⟩
    intro i u
    obtain ⟨p,hp',hw,hb,ho⟩ := h.block i u
    refine ⟨⟨_,hp'⟩,fun g => ?_⟩
    simpa only [extend, hw,Units.val_one,one_mul,hb] using he.single p i ho g
  · intro f hs
    refine ⟨h.semi hs,?_⟩
    intro i j g
    obtain ⟨p,hp',hw,hb,ho⟩ := h.power i j
    have he := h.extend_isProduct fun l => (hs l).isKPBlockFunction
    simpa only [extend, hp',hw,hb] using he.single p i ho g

end KPLeviPresentation
end Langlands.KazhdanPatterson
