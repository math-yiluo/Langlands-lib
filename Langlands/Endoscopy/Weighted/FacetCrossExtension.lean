import Langlands.Endoscopy.Weighted.LeadingHeightMotion
import Langlands.Endoscopy.Weighted.FacetFixedProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetCoordinatesProof
import Langlands.Endoscopy.Weighted.NestedParabolicProof
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetInheritedTop

/-! # Extending motion across a change of chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel MulAction
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u' b
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Extend a motion between two charts of a subsystem to the corresponding
ambient charts. The two positions solve the respective ambient equations. -/
def FacetCrossExtensionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → C.Realizes t →
  ∀ (h : S ⊆ R) (i : M.G ⟶ C.G), C.Restricts M h i →
  ∀ (g : GeometricLie.Points (SeparableClosure F) M.G),
    (∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) →
  ∀ (s : Transport R k), (C.rechart (g ≫ i.hom.hom)).Realizes s →
  ∀ (v w : ToralPoint D ℚ), t.Position v → s.Position w →
  ∀ m : rationalPoints M.G, M.CarriesTo g v w m →
    C.CarriesTo (g ≫ i.hom.hom) v w (rationalPoints.map i m)

namespace LeadingMotion

variable {D : BasedDatum.{i,x,y}} {R S T U : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {i : M.G ⟶ C.G}
  {t s : Transport R k} {q : Transport S k} {v w z : ToralPoint D ℚ} {d : ℚ} {N : ℕ}
  {W : Words U}

/-- Lift a position of a subsystem to the ambient fixed apartment, leaving
its root coordinates and all descent-fixed characters unchanged. -/
theorem liftPosition (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hq : t.Restricts q h) (hv : t.Admissible v d)
    (hw : q.Admissible w d) :
    ∃ z, t.Admissible z d ∧ (∀ a : S, z (D.datum.root a) = w (D.datum.root a)) ∧
      ∀ χ : D.X, (∀ τ, t.weight τ χ = χ) → z χ = w χ := by
  classical
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  let _ := Fintype.ofFinite H
  have hn : ¬ ringChar k ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      H.subtype Subtype.val_injective
  let m : ToralPoint D ℚ := (Fintype.card H : ℚ)⁻¹ •
    ∑ g : H, (w - v).comp g.val.toLinearMap
  have hm (χ : D.X) : m χ = (Fintype.card H : ℚ)⁻¹ * ∑ g : H, (w - v) (g.val χ) := by
    simp [m, LinearMap.sum_apply]
  have hinv (τ : TameOperator k) (χ : D.X) : m (t.weight τ χ) = m χ := by
    let g : H := ⟨t.weight τ, show t.weight τ ∈ (H : Set _) by rw [hH]; exact ⟨τ, rfl⟩⟩
    rw [hm, hm]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight g) (fun a : H => (w - v) (a.val χ))
  have agree (χ : D.X) (hχ : ∀ τ, (w - v) (t.weight τ χ) = (w - v) χ) :
      (v + m) χ = w χ := by
    have he (g : H) : (w - v) (g.val χ) = (w - v) χ := by
      obtain ⟨τ, hτ⟩ : g.val ∈ Set.range t.weight := hH ▸ g.property
      rw [← hτ, hχ τ]
    have hn0 : (Fintype.card H : ℚ) ≠ 0 := by positivity
    rw [LinearMap.add_apply, hm]
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn0,
      LinearMap.sub_apply, add_sub_cancel]
  refine ⟨v + m, ⟨?_, ?_, hv.2.2⟩, ?_, fun χ hχ => agree χ (fun τ => by rw [hχ τ])⟩
  · intro τ a
    rw [LinearMap.add_apply, LinearMap.add_apply, ← t.root, hinv, t.root,
      add_right_comm, hv.1 τ a]
  · intro χ
    rw [LinearMap.add_apply, hm]
    apply primeDen_add hp.1 (hv.2.1 χ)
    apply primeDen_mul hp.1 (primeDen_inv_nat hn)
    apply primeDen_sum hp.1
    intro g _
    exact primeDen_sub hp.1 (hw.2.1 _) (hv.2.1 _)
  · intro a
    apply agree
    intro τ
    rw [← hq.weight, q.root, LinearMap.sub_apply, LinearMap.sub_apply]
    linarith only [hw.1 τ a, hq.position hv.1 τ a]

variable {V : Type b} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- Project a rational displacement to the fixed central subspace. -/
def displacement (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D) (S : Set D.I)
    (x : ToralPoint D ℚ) : t.flat e S :=
  (t.flat e S).orthogonalProjectionOnto (e.symm
    (LinearMap.liftBaseChange ℚ ((Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap ∘ₗ x)))

theorem eval_displacement (he : t.Invariant e) (ht : C.Realizes t) (hi : C.Restricts M h i)
    (x : ToralPoint D ℚ) (χ : rationalCharacters M.G) :
    M.eval t e (displacement t e S x) χ = (x (LeviHeight.restrict M.p M.L χ) : ℝ) := by
  change e ((displacement t e S x).val) (ratMap D.X _) = _
  unfold displacement
  rw [Transport.eval_orthogonalProjection he h _ (fun a => M.reflection_character a χ)
    (Chart.Restricts.weight_restrict ht hi χ), LinearEquiv.apply_symm_apply]
  simp [ratMap]

local notation "K" => SeparableClosure F

private theorem rechart_back (g : GeometricLie.Points K M.G) :
    (M.rechart g).rechart g⁻¹ = M := by
  have he : ((M.rechart g).rechart g⁻¹).expand = M.expand := by
    apply LinearEquiv.ext
    rintro ⟨X,z⟩
    rw [Chart.rechart_expand, Chart.rechart_expand]
    change adjoint M.G K g⁻¹ (adjoint M.G K g _) = _
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rfl
  cases M
  unfold Chart.rechart
  congr 1
  · exact inv_mul_cancel_left _ _

private theorem reverse_height {a : WithTop ℝ} {b c : ℝ}
    (h : -a + ↑b = ↑c) : a + ↑(-b) = ↑(-c) := by
  cases a with
  | top => simp at h
  | coe a =>
    change (↑(-a) : WithTop ℝ) + ↑b = ↑c at h
    simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at h ⊢
    linarith

/-- Reverse a motion from the changed chart to the initial chart. -/
theorem reverse {g : GeometricLie.Points K M.G} {m : rationalPoints M.G}
    (hm : (M.rechart g).CarriesTo g⁻¹ w v m) : M.CarriesTo g v w m⁻¹ where
  height χ := by
    have hh := hm.height χ
    change LocalField.algebraicExtensionAddValuation F K
        (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K)
          (g⁻¹ ≫ χ.toMul.hom.hom)).val + (valuationHeight M.G m χ : WithTop ℝ) =
      (((v - w) (LeviHeight.restrict M.p M.L χ) : ℚ) : ℝ) at hh
    rw [GrpObj.inv_comp, map_inv, Units.val_inv_eq_inv_val, AddValuation.map_inv] at hh
    rw [valuationHeight_inv, AddMonoidHom.neg_apply, ← neg_sub v w,
      LinearMap.neg_apply, Rat.cast_neg]
    exact reverse_height hh
  bounds d X := by
    let Y := adjoint M.G K (Lie.affineMap M.G (Algebra.ofId F K)
      (AffineWeil.sectionsCoeffEquiv F M.G m⁻¹)) X
    have hh := hm.bounds d Y
    change ((M.rechart g).rechart g⁻¹).splitBound v d
      (adjoint M.G K (Lie.affineMap M.G (Algebra.ofId F K)
        (AffineWeil.sectionsCoeffEquiv F M.G m)) Y) ↔ (M.rechart g).splitBound w d Y at hh
    unfold Y at hh
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one, map_one, Module.End.one_apply, Chart.rechart_bound, inv_inv,
      Chart.rechart_bound] at hh
    change M.splitBound v d (adjoint M.G K g⁻¹ (adjoint M.G K g X)) ↔ _ at hh
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hh
    exact hh.symm

/-- Descend in the subgroup, starting in the changed chart, and lift the
result to a position satisfying the original ambient equations. -/
theorem descend (hD : FacetPositionDescentStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hi : C.Restricts M h i) (hW : M.NormalizedBy W)
    (hq : t.Restricts q h) (hM : M.Realizes q) (hmax : M.MaxApartment)
    {g : GeometricLie.Points K M.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    {q' : Transport S k} (hM' : (M.rechart g).Realizes q')
    (hv : t.Admissible v d) (hw : q'.Admissible w d) :
    ∃ z, t.Admissible z d ∧ ∃ p, M.CarriesTo g z w p := by
  let E := (M.rechart g).rechart g⁻¹
  have hE : E = M := rechart_back g
  have hfix : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g⁻¹ = g⁻¹ := by
    intro σ hσ
    rw [smul_inv', hg σ hσ]
  obtain ⟨z, m, hz, hm⟩ := hD hp hr W q' (hW.rechart g) hM' g⁻¹ hfix q
    (show E.Realizes q by rw [hE]; exact hM) (Set.Subset.refl S) (𝟙 E.G)
    (Chart.Restricts.refl E) (show E.MaxApartment by rw [hE]; exact hmax)
    w d hw 1 (by
      refine ⟨g⁻¹, fun r X => ?_⟩
      rw [map_one, map_one, mul_one, Chart.rechart_bound]
      change (M.rechart g).splitBound w r
        (adjoint M.G K (g⁻¹)⁻¹ (adjoint M.G K (g⁻¹ ≫ 𝟙 _) X)) ↔ _
      rw [Category.comp_id, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply])
  obtain ⟨p, hb⟩ : ∃ p, M.CarriesTo g z w p := ⟨_, reverse (M := M) (g := g) hm⟩
  obtain ⟨z', hz', ha, hχ⟩ := liftPosition hp hr ht hq hv hz
  refine ⟨z', hz', p, ⟨fun χ => ?_, fun r X => ?_⟩⟩
  · rw [LinearMap.sub_apply, hχ _ (Chart.Restricts.weight_restrict ht hi χ),
      ← LinearMap.sub_apply]
    exact hb.height χ
  · exact (hb.bounds r X).trans ((M.splitBound_eq_iff.mpr ha) r X).symm

private theorem cancel_val {a : WithTop ℝ} {b c e f : ℝ}
    (hb : a + ↑b = ↑e) (hc : a + ↑c = ↑f) : b - c = e - f := by
  cases a with
  | top => simp at hb
  | coe a =>
    simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at hb hc
    linarith

/-- Compare two moves with the same change of chart. The valuation of
the geometric conjugator cancels on every rational character. -/
theorem height_sub {g : GeometricLie.Points K M.G} {p p₀ : rationalPoints M.G}
    {z₀ w₀ : ToralPoint D ℚ} (hp : M.CarriesTo g z w p) (hp₀ : M.CarriesTo g z₀ w₀ p₀)
    (χ : rationalCharacters M.G) :
    (valuationHeight M.G p - valuationHeight M.G p₀) χ =
      (((w - z) - (w₀ - z₀)) (LeviHeight.restrict M.p M.L χ) : ℝ) := by
  rw [AddMonoidHom.sub_apply, LinearMap.sub_apply, Rat.cast_sub]
  exact cancel_val (hp.height χ) (hp₀.height χ)

/-- Two moves into the same changed apartment with a common endpoint
give an ordinary motion in the original chart. -/
theorem quotient {g : GeometricLie.Points K C.G} {p n : rationalPoints C.G}
    (hp : C.CarriesTo g z w p) (hn : C.CarriesTo g v w n) :
    C.Carries v z (p⁻¹ * n) where
  height χ := by
    rw [valuationHeight_mul, valuationHeight_inv, add_comm, ← sub_eq_add_neg, height_sub hn hp,
      sub_sub_sub_cancel_left]
  bounds r X := by
    rw [← hp.bounds, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul,
      mul_inv_cancel_left]
    exact hn.bounds r X

private theorem rechart_one (C : Chart R P) : C.rechart 1 = C := by
  have he : (C.rechart 1).expand = C.expand := by
    apply LinearEquiv.ext
    rintro ⟨X,z⟩
    rw [Chart.rechart_expand, map_one, Module.End.one_apply]
    rfl
  cases C
  unfold Chart.rechart
  congr 1
  exact one_mul _

private theorem carries_one {m : rationalPoints M.G} :
    M.CarriesTo 1 v w m ↔ M.Carries v w m := by
  constructor
  · intro hm
    constructor
    · intro χ
      simpa only [MonObj.one_comp, map_one, Units.val_one, AddValuation.map_one,
        zero_add, WithTop.coe_eq_coe] using hm.height χ
    · intro r X
      simpa only [Chart.rechart_bound, inv_one, map_one, Module.End.one_apply] using hm.bounds r X
  · intro hm
    constructor
    · intro χ
      simp only [MonObj.one_comp, map_one, Units.val_one, AddValuation.map_one, zero_add,
        hm.height]
    · intro r X
      simpa only [Chart.rechart_bound, inv_one, map_one, Module.End.one_apply] using hm.bounds r X

/-- The identity change gives the forward implication for ordinary motions. -/
theorem extend (hX : FacetCrossExtensionStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (ht : C.Realizes t) (hi : C.Restricts M h i)
    (hv : t.Position v) (hw : t.Position w) {m : rationalPoints M.G} (hm : M.Carries v w m) :
    C.Carries v w (rationalPoints.map i m) := by
  have hx := hX hp hr W t hW ht h i hi 1 (fun σ _ => smul_one σ) t
  rw [MonObj.one_comp] at hx
  exact carries_one.mp (hx (by rw [rechart_one]; exact ht) v w hv hw m (carries_one.mpr hm))

theorem carries_lift {m : rationalPoints M.G} (ht : C.Realizes t) (hi : C.Restricts M h i)
    (hm : M.Carries v w m) (ha : ∀ a : S, z (D.datum.root a) = w (D.datum.root a))
    (hb : ∀ χ : D.X, (∀ τ, t.weight τ χ = χ) → z χ = w χ) : M.Carries v z m where
  height χ := by
    rw [hm.height, LinearMap.sub_apply, LinearMap.sub_apply,
      hb _ (Chart.Restricts.weight_restrict ht hi χ)]
  bounds r X := ((M.splitBound_eq_iff.mpr ha) r _).trans (hm.bounds r X)

/-- Cancel the reference height, extend the subgroup move, and take the
quotient with the prescribed ambient representative. -/
theorem factor (hX : FacetCrossExtensionStatement.{i,x,y,r,u})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (ht : C.Realizes t) (hi : C.Restricts M h i)
    {g : GeometricLie.Points K M.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (hs : (C.rechart (g ≫ i.hom.hom)).Realizes s) (he : t.Invariant e)
    {z₀ w₀ : ToralPoint D ℚ} {p p₀ : rationalPoints M.G} {n : rationalPoints C.G}
    (hz : t.Position z) (hw : s.Position w)
    (h₀ : M.CarriesTo g z₀ w₀ p₀) (h : M.CarriesTo g z w p)
    (hn : C.CarriesTo (g ≫ i.hom.hom) v w n) :
    HeightMotion (C := C) (M := M) i p₀ n v z
      (displacement t e S ((w - z) - (w₀ - z₀))) (displacement t e R (z - v)) := by
  have hy := quotient (hX hp hr W t hW ht _ i hi g hg s hs z w hz hw p h) hn
  refine ⟨p, _, (mul_inv_cancel_left _ _).symm, hy, ?_, ?_⟩
  · ext χ
    exact (height_sub h h₀ χ).trans (eval_displacement he ht hi _ χ).symm
  · ext χ
    exact (hy.height χ).trans (eval_displacement he ht (Chart.Restricts.refl C) _ χ).symm

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {M' : Chart S Q} {j : M'.G ⟶ E.G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem id_comp {G : GroupScheme (Spec (CommRingCat.of F))}
    (g : GeometricLie.Points K G) : g ≫ (show G ⟶ G from 𝟙 G).hom.hom = g :=
  Category.comp_id g

/-- Use the comparison of motions in the subgroup at a common position. -/
theorem paired (hD : FacetPositionDescentStatement.{i,x,y,r,u})
    (hA : FacetAcrossStatement.{i,x,y,r,u,u'})
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (hW' : E.NormalizedBy W) (ht : C.Realizes t) (ht' : E.Realizes t)
    (hi : C.Restricts M h i) (hj : E.Restricts M' h j)
    {g : GeometricLie.Points K M.G} {g' : GeometricLie.Points (SeparableClosure L) M'.G}
    (hg : M.PairedTransporters M' g g') (hs : (C.rechart (g ≫ i.hom.hom)).Realizes s)
    (hs' : (E.rechart (g' ≫ j.hom.hom)).Realizes s) (hmax : M.MaxApartment)
    (hv : t.Admissible v d) (hw : s.Admissible w d) :
    ∃ z, t.Admissible z d ∧ ∃ p p', M.CarriesTo g z w p ∧ M'.CarriesTo g' z w p' := by
  obtain ⟨q,hq,hM⟩ := subsystemTransportStatement ht hi
  obtain ⟨q₁,hq₁,hM'⟩ := subsystemTransportStatement ht' hj
  obtain ⟨q',hq',hG⟩ := subsystemTransportStatement hs (hi.rechart g)
  obtain ⟨q₂,hq₂,hG'⟩ := subsystemTransportStatement hs' (hj.rechart g')
  obtain rfl := hq.unique hq₁
  obtain rfl := hq'.unique hq₂
  have hw' : q'.Admissible w d := ⟨hq'.position hw.1, hw.2⟩
  obtain ⟨z,hz,hm⟩ := descend hD hp hr ht hi (hW.restrict hi) hq hM hmax hg.1 hG hv hw'
  have hz' : q.Admissible z d := ⟨hq.position hz.1, hz.2⟩
  obtain ⟨f⟩ := coordinatesStatement hM
  obtain ⟨b⟩ := coordinatesStatement hM'
  obtain ⟨f'⟩ := coordinatesStatement hG
  obtain ⟨b'⟩ := coordinatesStatement hG'
  have hmove := hA hp hr W q (hW.restrict hi) (hW'.restrict hj) hM hM'
    _ _ _ (Chart.Restricts.refl M) (Chart.Restricts.refl M') g g' hg q'
  rw [id_comp g, id_comp g'] at hmove
  obtain ⟨_,p,p',hp,hp',_⟩ := hmove hG hG' f b f' b' z w d hz' hw' hm
  exact ⟨z,hz,p,p',hp,hp'⟩

end LeadingMotion

open LeadingMotion in
/-- Motion with common heights follows from position descent in the first
field, comparison in the subgroup, and extension of motion across charts. -/
theorem leadingHeightMotion_of_crossExtension
    (hD : FacetPositionDescentStatement.{i,x,y,r,u})
    (hA : FacetAcrossStatement.{i,x,y,r,u,u'})
    (hX : FacetCrossExtensionStatement.{i,x,y,r,u})
    (hX' : FacetCrossExtensionStatement.{i,x,y,r,u'}) :
    LeadingHeightMotionStatement.{i,x,y,r,u,u',b} := by
  intro D R S T k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hW hW' ht ht'
    M M' h i j hi hj g g' hg s hs hs' _ _ hmax _ H H' l u hu a a' ha ha' _ _ _ _
    V _ _ _ e he v w d hv hw n n' hn hn'
  have hpair := fun z (hz : s.Admissible z d) =>
    paired hD hA hp hr hW hW' ht ht' hi hj hg hs hs' hmax hv hz
  obtain ⟨z₀, _, p₀, p₀', h₀, h₀'⟩ := hpair w hw
  refine ⟨p₀, p₀', ?_⟩
  intro w' hw' m m' hm hm'
  obtain ⟨z, hz, hrz, hχz⟩ := liftPosition hp hr hs hu hw hw'
  have h₁ := LeadingMotion.extend hX hp hr (hW.rechart _) hs ha hw.1 hz.1
    (carries_lift hs ha hm hrz hχz)
  have h₂ := LeadingMotion.extend hX' hp hr (hW'.rechart _) hs' ha' hw.1 hz.1
    (carries_lift hs' ha' hm' hrz hχz)
  obtain ⟨v', hv', p, p', hm₁, hm₂⟩ := hpair z hz
  exact ⟨v', displacement t e S ((z - v') - (w - z₀)), displacement t e R (v' - v), hv',
    factor hX hp hr hW ht hi hg.1 hs he hv'.1 hz.1 h₀ hm₁ ((hn.left_iff _).mpr h₁),
    factor hX' hp hr hW' ht' hj hg.2.1 hs' he hv'.1 hz.1 h₀' hm₂ ((hn'.left_iff _).mpr h₂)⟩

end Langlands.Endoscopy.Weighted.Facet
