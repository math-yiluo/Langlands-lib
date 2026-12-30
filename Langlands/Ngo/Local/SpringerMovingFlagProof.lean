import Langlands.Ngo.Local.SpringerMovingFlag
import Langlands.GroupScheme.Loop.SpringerOpenProof
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.GroupScheme.Loop.IntegralityProof
import Langlands.Ngo.RegularOrbitProof
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Lifting a moving classical flag to the affine flag variety -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.FppfTorsor.TwistBaseChange
open Langlands.GroupScheme.Loop.SpringerDatum

namespace Langlands.Ngo.Local
open Hitchin
namespace SpringerFlag

section Loop
variable {κ : CommRingCat.{u}} {H : GroupScheme (Spec (CommRingCat.of (PowerSeries κ)))}
    {A B : CommAlgCat.{u} κ}

private theorem reflect_open {F U : CommAlgCat.{u} κ ⥤ Type (u+1)} {j : U ⟶ F}
    (hj : IsOpenImmersionOnAffines j) (hA : IsField A) (x : F.obj A) (f : A ⟶ B) [Nontrivial B]
    (hx : x ∉ Set.range (j.app A)) : F.map f x ∉ Set.range (j.app B) := by
  obtain ⟨s, hs⟩ := hj.2 A x
  intro h
  have hn : ∃ a ∈ s, a ≠ 0 := by
    by_contra! he
    have hz : Ideal.span (f.hom '' s) ≤ (⊥ : Ideal B) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      rw [he a ha, map_zero]; exact Ideal.zero_mem _
    rw [(hs B f).mp h] at hz
    exact top_ne_bot (le_bot_iff.mp hz)
  obtain ⟨a, ha, hne⟩ := hn
  apply hx
  rw [← F.map_id_apply A x, hs]
  obtain ⟨b, hb⟩ := hA.mul_inv_cancel hne
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hb]
  exact Ideal.mul_mem_right b _ (Ideal.subset_span ⟨a, ha, rfl⟩)

private theorem trivial_regular {S : Scheme.{u}} {G : GroupScheme S} {V : Over S}
    [ModObj G.X V] {T : Over S} [Flat ((baseChange T.hom).obj G).X.hom]
    [LocallyOfFinitePresentation ((baseChange T.hom).obj G).X.hom]
    {U : V.left.Opens} (hU : HiggsPair.StableOpen G U (V := V))
    (s : (trivial ((baseChange T.hom).obj G)).SectionMap V)
    (hs : Set.range (unitValue (B := T) s).left ⊆ U) :
    ∀ p, SectionMap.projection s p ∈ U := by
  let H' := (baseChange T.hom).obj G
  let Z := (Over.map T.hom).obj H'.X
  let j : Z ⟶ T := Over.homMk H'.X.hom rfl
  let e : Over.mk j.left ⟶ H'.X := Over.homMk (𝟙 _) (Category.id_comp _)
  have h : SectionMap.projection s = (sectionsEquiv G j e • (j ≫ unitValue (B := T) s)).left := by
    rw [← value_of_trivial, Over.comp_left, SectionMap.value_left]
    change _ = 𝟙 _ ≫ 𝟙 _ ≫ _
    rw [Category.id_comp, Category.id_comp]; rfl
  intro p
  rw [h, hU.on_points]
  exact hs ⟨j.left p, rfl⟩

variable [Smooth H.X.hom] [IsAffineHom H.X.hom]

omit [IsAffineHom H.X.hom] in
private theorem nonregular_loop (D : SpringerDatum H)
    (hU : HiggsPair.StableOpen H D.regular (V := D.V))
    (x : D.fibre.toFunctor.obj A) (hx : x ∉ Set.range (D.regularInclusion.app A))
    (g : (loop H).obj A) (hg : ofCoset H A (QuotientGroup.mk g) = x.val) :
    OnSection D (fun y => ¬ Set.range y.left ⊆ D.regular) x g := by
  refine ⟨hg, ?_⟩
  rw [ofCoset_mk] at hg
  obtain ⟨s⟩ := (D.mem_fibre_iff (ofLoop H g)).mp (hg.symm ▸ x.property)
  refine ⟨unitValue (B := discSpec A) s.val, ?_, fun hs => hx ?_⟩
  · have h := congrArg ((overIso (puncture A)).hom ≫ ·) s.property
    change (overIso (puncture A)).hom ≫ SectionMap.value s.val
      ((sectionsEquiv H (puncture A)).symm g) = _ at h
    have e := (value_of_trivial (G := H) (puncture A) s.val
      ((sectionsEquiv H (puncture A)).symm g)).symm.trans h
    rw [(sectionsEquiv H (puncture A)).apply_symm_apply g, comp_toUnit_assoc] at e
    exact eq_inv_smul_iff.mpr e
  · exact ⟨⟨_, (D.mem_locus_iff D.regular (ofLoop H g)).mpr
      ⟨s, trivial_regular hU s.val hs⟩⟩, Subtype.ext hg⟩

private theorem onSection_field (D : SpringerDatum H)
    (hU : HiggsPair.StableOpen H D.regular (V := D.V))
    {R : Type u} [Field R] [Algebra κ R] [IsAlgClosed R]
    (x : D.fibre.toFunctor.obj (CommAlgCat.of κ R)) (hx : x ∉ Set.range (D.regularInclusion.app _)) :
    ∃ g : (loop H).obj (CommAlgCat.of κ R),
      OnSection D (fun y => ¬ Set.range y.left ⊆ D.regular) x g := by
  obtain ⟨c, hc⟩ := (fieldCosetComparison H R (.inl inferInstance)).2 x.val
  obtain ⟨g, rfl⟩ := Quotient.exists_rep c
  exact ⟨g, nonregular_loop D hU x hx g hc⟩

omit [IsAffineHom H.X.hom] in
/-- Transport a section along a map of coefficient rings and change the frame by a positive loop. -/
theorem lift_section (D : SpringerDatum H) (f : A ⟶ B)
    {x : D.fibre.toFunctor.obj A} {g : (loop H).obj A} {y : discSpec A ⟶ D.V}
    (hg : ofCoset H A (QuotientGroup.mk g) = x.val)
    (hy : puncture A ≫ y = (g⁻¹ : puncturedSpec A ⟶ H.X) • (toUnit _ ≫ D.gamma))
    (u : (positive H).obj B) (P : (discSpec B ⟶ D.V) → Prop)
    (hu : P ((u⁻¹ : discSpec B ⟶ H.X) • (discSpecMap f ≫ y))) :
    OnSection D P (D.fibre.toFunctor.map f x) ((loop H).map f g * (inclusion H).app B u) := by
  refine ⟨?_, _, ?_, hu⟩
  · change _ = mapGrassmannian H f x.val
    rw [← hg, ofCoset_natural]
    apply congrArg (ofCoset H B)
    apply Eq.symm
    change QuotientGroup.mk ((loop H).map f g) = _
    apply QuotientGroup.eq.mpr
    rw [inv_mul_cancel_left]
    exact ⟨u, rfl⟩
  · have he : puncture B ≫ discSpecMap f = puncturedSpecMap f ≫ puncture A :=
      Over.OverMorphism.ext (puncture_naturality f)
    rw [ModObj.comp_smul, ← Category.assoc, he, Category.assoc, hy, ModObj.comp_smul,
      comp_toUnit_assoc, ← mul_smul]
    apply congrArg (fun w : puncturedSpec B ⟶ H.X => w • (toUnit _ ≫ D.gamma))
    change (inclusion H).app B u⁻¹ * (loop H).map f g⁻¹ =
      ((loop H).map f g * (inclusion H).app B u)⁻¹
    rw [map_inv, map_inv, mul_inv_rev]

omit [Smooth H.X.hom] in
private theorem ratio (f : A ⟶ B) (hf : Function.Injective f.hom)
    {g h : (loop H).obj A} {u : (positive H).obj B}
    {P : (discSpec B ⟶ H.X) → Prop}
    (he : ByIntegral H P ((loop H).map f h) ((loop H).map f g * (inclusion H).app B u)) :
    ∃ t : (positive H).obj A, P (((positive H).map f t)⁻¹ * u) := by
  obtain ⟨v, hv, hp⟩ := he
  have hi := (integrality H B).1
  have hr : (loop H).map f (g⁻¹ * h) ∈ integral H B := by
    refine ⟨u * v⁻¹, ?_⟩
    rw [map_mul, map_inv, hv, map_mul, map_inv, mul_inv_rev, mul_inv_rev, inv_inv,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  obtain ⟨t, ht⟩ := ((integrality H A).2 f hf).1 _ |>.mp hr
  refine ⟨t, ?_⟩
  have eq : ((positive H).map f t)⁻¹ * u = v := by
    apply hi
    have hn := ConcreteCategory.congr_hom ((inclusion H).naturality f) t
    change (inclusion H).app B ((positive H).map f t) = (loop H).map f ((inclusion H).app A t) at hn
    rw [map_mul, map_inv, hn, ht, map_mul, map_inv, mul_inv_rev, inv_inv, hv, mul_assoc]
  exact eq.symm ▸ hp

end Loop

variable {k K R Ω : Type u} [Field k] [Field K] [Algebra k K]
    [Field R] [Algebra K R] [Field Ω] [Algebra K Ω]

private theorem factor_field {L : Type u} [Field L] [Algebra K L] [IsAlgClosed L]
    (r : R →ₐ[K] L) (i : L →ₐ[K] Ω) (E : IntermediateField K Ω) (j : R →ₐ[K] E)
    (he : E.val.comp j = i.comp r) (ha : letI := j.toRingHom.toAlgebra; Algebra.IsAlgebraic R E) :
    ∃ l : E →ₐ[K] L, E.val = i.comp l := by
  let := j.toRingHom.toAlgebra
  let := r.toRingHom.toAlgebra
  let := i.toRingHom.toAlgebra
  let := (i.comp r).toRingHom.toAlgebra
  have : IsScalarTower R L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : E →ₐ[R] Ω := { E.val.toRingHom with commutes' := fun x => DFunLike.congr_fun he x }
  have he' (x : E) : E.val x ∈ i.range := by
    have hx : IsAlgebraic R (e x) := IsAlgebraic.algHom e (ha.isAlgebraic x)
    have hm := mem_algebraicClosure_iff.mpr (hx.tower_top L)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L Ω)] at hm
    exact IntermediateField.mem_bot.mp hm
  let f := AlgEquiv.ofInjective i i.injective
  refine ⟨f.symm.toAlgHom.comp (E.val.codRestrict i.range he'), ?_⟩
  ext x
  exact congrArg Subtype.val (f.apply_symm_apply (⟨E.val x, he' x⟩ : i.range)).symm

section Reduction

local notation "𝒟" R:max => discSpec (k := CommRingCat.of K) (CommAlgCat.of K R)
local notation "π₀" => springerDiscStructure k K
local notation "𝒮" R:max => residueTest k K R

private theorem disc_hom (k K R : Type u) [Field k] [Field K] [Algebra k K]
    [Field R] [Algebra K R] :
    (discSpec (k := CommRingCat.of K) (CommAlgCat.of K R)).hom ≫ springerDiscStructure k K =
    Spec.map (CommRingCat.ofHom (PowerSeries.C (R := R))) ≫ (residueTest k K R).hom := by
  change Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap K R))) ≫ Spec.map _ =
    _ ≫ Spec.map (CommRingCat.ofHom ((algebraMap K R).comp (algebraMap k K)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact PowerSeries.map_C (algebraMap K R) (algebraMap k K x)

private theorem zero_const (R : Type u) [Field R] :
    Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R))) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C (R := R))) = 𝟙 (Spec (CommRingCat.of R)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1

private def origin (k K R : Type u) [Field k] [Field K] [Algebra k K] [Field R] [Algebra K R] :
    residueTest k K R ⟶ (Over.map (springerDiscStructure k K)).obj
      (discSpec (k := CommRingCat.of K) (CommAlgCat.of K R)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R)))) (by
    change _ ≫ (discSpec (k := CommRingCat.of K) (CommAlgCat.of K R)).hom ≫
      springerDiscStructure k K = _
    rw [disc_hom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (residueTest k K R).hom)
      (zero_const R)).trans (Category.id_comp _)))

private def discProjection : (Over.map π₀).obj (𝒟 R) ⟶ 𝒮 R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (PowerSeries.C (R := R)))) (disc_hom k K R).symm

variable {V : Over (Spec (CommRingCat.of k))}

/-- Evaluate a section on the closed point of the disc. -/
def reduce (y : 𝒟 R ⟶ (Over.pullback π₀).obj V) : 𝒮 R ⟶ V :=
  origin k K R ≫ point π₀ V _ y

/-- The underlying scheme map of the reduced section. -/
theorem reduce_left (y : 𝒟 R ⟶ (Over.pullback π₀).obj V) :
    (reduce (V := V) (K := K) (R := R) y).left =
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R))) ≫
        y.left ≫ pullback.fst V.hom π₀ := rfl

/-- Reduction commutes with extension of the field of coefficients. -/
theorem reduce_map (i : R →ₐ[K] Ω) (y : 𝒟 R ⟶ (Over.pullback π₀).obj V) :
    reduce (V := V) (K := K) (R := Ω) (discSpecMap (k := CommRingCat.of K) (CommAlgCat.ofHom i) ≫ y) =
      residueMap k i ≫ reduce (V := V) (K := K) (R := R) y := by
  apply Over.OverMorphism.ext
  rw [reduce_left, Over.comp_left, Over.comp_left, reduce_left]
  change Spec.map _ ≫ (Spec.map (CommRingCat.ofHom (PowerSeries.map i.toRingHom)) ≫ y.left) ≫ _ =
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ Spec.map _ ≫ _
  have he : Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := Ω))) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.map i.toRingHom)) =
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R))) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  erw [Category.assoc, ← Category.assoc, he, Category.assoc]

private theorem all_of_origin (R : Type u) [Field R]
    (W : TopologicalSpace.Opens (PrimeSpectrum (PowerSeries R)))
    (h : PrimeSpectrum.comap (PowerSeries.constantCoeff (R := R)) (IsLocalRing.closedPoint R) ∈ W) :
    ∀ p, p ∈ W := by
  have : IsLocalHom (PowerSeries.constantCoeff (R := R)) :=
    ⟨fun _ => PowerSeries.isUnit_iff_constantCoeff.mpr⟩
  rw [IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff (R := R))] at h
  exact fun p => (IsLocalRing.specializes_closedPoint p).mem_open W.isOpen h

private theorem reduce_nonregular {U : V.left.Opens} (y : 𝒟 R ⟶ (Over.pullback π₀).obj V)
    (hy : ¬ ∀ p, (y.left ≫ pullback.fst V.hom π₀) p ∈ U) :
    ¬ Set.range (reduce (V := V) (K := K) (R := R) y).left ⊆ U := by
  intro hx
  apply hy
  intro p
  have h : (reduce (V := V) (K := K) (R := R) y).left (IsLocalRing.closedPoint R) ∈ U := hx ⟨_, rfl⟩
  rw [reduce_left] at h
  exact all_of_origin R ((y.left ≫ pullback.fst V.hom π₀) ⁻¹ᵁ U) h p

variable {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Lift a group element to a constant positive loop. -/
def liftConstant (z : 𝒮 R ⟶ G.X) : 𝒟 R ⟶ ((baseChange π₀).obj G).X :=
  (point π₀ G.X _).symm (discProjection (k := k) (K := K) (R := R) ≫ z)

/-- Constant positive loops reduce to their defining elements. -/
theorem reduce_constant (z : 𝒮 R ⟶ G.X) :
    reduce (V := G.X) (K := K) (R := R) (liftConstant (G := G) z) = z := by
  unfold reduce liftConstant
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have he : origin k K R ≫ discProjection (k := k) (K := K) (R := R) = 𝟙 (𝒮 R) :=
    Over.OverMorphism.ext (zero_const R)
  rw [he, Category.id_comp]

/-- Reduction of positive loops as a homomorphism. -/
def reduceGroup : (𝒟 R ⟶ ((baseChange π₀).obj G).X) →* (𝒮 R ⟶ G.X) :=
  (G.points.map (origin k K R).op).hom.comp (baseChangePointsEquiv π₀ G (𝒟 R)).toMonoidHom

/-- Reduction intertwines the inverse actions on sections and residue points. -/
theorem reduce_smul (b : SchemeAction G V) (u : 𝒟 R ⟶ ((baseChange π₀).obj G).X)
    (y : 𝒟 R ⟶ (Over.pullback π₀).obj V) :
    letI := b
    letI := action π₀ G V
    reduce (V := V) (K := K) (R := R) (u⁻¹ • y) =
      b.act (reduce (V := G.X) (K := K) (R := R) u)⁻¹ (reduce (V := V) (K := K) (R := R) y) := by
  let := b
  let := action π₀ G V
  have h : reduce (V := G.X) (K := K) (R := R) u⁻¹ = (reduce (V := G.X) (K := K) (R := R) u)⁻¹ :=
    map_inv (reduceGroup (G := G) (K := K) (R := R)) u
  rw [← h]
  unfold reduce
  rw [point_smul, ModObj.comp_smul]
  rfl

local notation "𝐻" => Functor.obj (baseChange π₀) G
local notation "𝐴" R:max => CommAlgCat.of K R
local notation "ι₊" => inclusion (k := CommRingCat.of K) 𝐻

private def liftFlag (i : R →ₐ[K] Ω) (g : (loops G K).obj (𝐴 R)) (z : 𝒮 Ω ⟶ G.X) : (loops G K).obj (𝐴 Ω) :=
  (loops G K).map (CommAlgCat.ofHom i) g * (ι₊).app (𝐴 Ω) (liftConstant (G := G) z)

set_option maxHeartbeats 1200000 in
private theorem reduce_ratio (i : R →ₐ[K] Ω) (t : 𝒟 R ⟶ (𝐻).X) (z : 𝒮 Ω ⟶ G.X) :
    reduce (V := G.X) (K := K) (R := Ω)
      (((discSpecMap (k := CommRingCat.of K) (CommAlgCat.ofHom i) ≫ t)⁻¹ *
        liftConstant (G := G) z) : 𝒟 Ω ⟶ (𝐻).X) =
      (residueMap k i ≫ reduce (V := G.X) (K := K) (R := R) t)⁻¹ * z := by
  let φ := reduceGroup (G := G) (K := K) (R := Ω)
  change φ ((discSpecMap (k := CommRingCat.of K) (CommAlgCat.ofHom i) ≫ t)⁻¹ *
    liftConstant (G := G) z) = _
  rw [map_mul, map_inv]
  exact congrArg₂ (· * ·) (congrArg Inv.inv (reduce_map (V := G.X) i t)) (reduce_constant (G := G) z)

variable [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G} (a : DiscParameter K p)

local instance : ModObj (𝐻).X (springerDatum p b ε a).V := (springerDatum p b ε a).action

/-- The structure map of the group over the disc is affine. -/
theorem affine_disc (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (K : Type u) [Field K] [Algebra k K] :
    IsAffineHom ((baseChange (springerDiscStructure k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (springerDiscStructure k K))
  infer_instance

set_option maxHeartbeats 1800000 in
private theorem no_descent (i : R →ₐ[K] Ω) (g h : (loops G K).obj (𝐴 R)) (z : 𝒮 Ω ⟶ G.X)
    {x : 𝒮 R ⟶ Lie.vectorScheme G} (hz : MovingBorel p b x i z) :
    ¬ SameFlag p ((loops G K).map (CommAlgCat.ofHom i) h) (liftFlag (G := G) i g z) := by
  intro hs
  let := affine_disc G K
  let := Algebra.compHom Ω (algebraMap k K)
  let P (v : 𝒟 Ω ⟶ (𝐻).X) := ∃ c : 𝒮 Ω ⟶ (principalBorel p).X,
    (reduce (V := G.X) (K := K) (R := Ω) v).left = c.left ≫ (principalBorelHom p).hom.hom.left
  obtain ⟨t, c, hc⟩ := ratio (κ := CommRingCat.of K) (H := 𝐻) (CommAlgCat.ofHom i)
    i.injective (g := g) (h := h) (u := liftConstant (G := G) z) (P := P) hs
  apply hz.2 (reduce (V := G.X) (K := K) (R := R) t)
  refine ⟨c, ?_⟩
  rw [← reduce_ratio (G := G) i t z]
  exact Over.OverMorphism.ext hc

set_option maxHeartbeats 2200000 in
private theorem fixed_lift (i : R →ₐ[K] Ω) (g : (loops G K).obj (𝐴 R)) (z : 𝒮 Ω ⟶ G.X)
    (x : (affineSpringer p b ε a).toFunctor.obj (𝐴 R))
    (y : 𝒟 R ⟶ (springerDatum p b ε a).V)
    (hg : letI := smoothDisc p K; ofCoset (k := CommRingCat.of K) 𝐻 (𝐴 R) (QuotientGroup.mk g) = x.val)
    (hy : puncture (k := CommRingCat.of K) (𝐴 R) ≫ y =
      (g⁻¹ : puncturedSpec (k := CommRingCat.of K) (𝐴 R) ⟶ (𝐻).X) •
        (toUnit _ ≫ (springerDatum p b ε a).gamma))
    (hz : MovingBorel p b (reduce (V := Lie.vectorScheme G) (K := K) (R := R) y) i z) :
    FixedAbove p b a ε ((affineSpringer p b ε a).toFunctor.map (CommAlgCat.ofHom i) x)
      (liftFlag (G := G) i g z) := by
  let := smoothDisc p K
  let := Algebra.compHom Ω (algebraMap k K)
  let P (v : 𝒟 Ω ⟶ (springerDatum p b ε a).V) :=
    ∃ w ∈ (SubgroupFunctor.range (principalBorelHom p)).lie Ω,
      (reduce (V := Lie.vectorScheme G) (K := K) (R := Ω) v).left = (Lie.vectorPoints G Ω w).left
  refine lift_section (κ := CommRingCat.of K) (springerDatum p b ε a) (CommAlgCat.ofHom i)
    (x := x) (g := g) (y := y) hg hy (liftConstant (G := G) z) P ?_
  obtain ⟨w, hw, he⟩ := hz.1
  refine ⟨w, hw, ?_⟩
  apply congrArg Over.Hom.left
  refine (reduce_smul b (K := K) (R := Ω) (liftConstant (G := G) z) _).trans ?_
  rw [reduce_constant]
  exact (congrArg (b.act z⁻¹) (reduce_map (V := Lie.vectorScheme G) i y)).trans he

set_option maxHeartbeats 2400000 in
private theorem move_closed [Finite k] [IsAlgClosed K] [Algebra.IsAlgebraic k K] [IsAlgClosed R]
    (h : ClassicalMovingFlagStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b)
    (hU : HiggsPair.StableOpen 𝐻 (springerDatum p b ε a).regular (V := (springerDatum p b ε a).V))
    (x : (affineSpringer p b ε a).toFunctor.obj (𝐴 R))
    (hx : x ∉ Set.range ((springerDatum p b ε a).regularInclusion.app _)) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
      (i : R →ₐ[K] Ω) (g : (loops G K).obj (𝐴 Ω)),
      FixedAbove p b a ε ((affineSpringer p b ε a).toFunctor.map (CommAlgCat.ofHom i) x) g ∧
      ∀ h : (loops G K).obj (𝐴 R), ¬ SameFlag p ((loops G K).map (CommAlgCat.ofHom i) h) g := by
  let := smoothDisc p K
  let := affine_disc G K
  obtain ⟨g, hg, y, hy, hn⟩ := onSection_field (κ := CommRingCat.of K) (R := R)
    (springerDatum p b ε a) hU x hx
  have hn' := reduce_nonregular (K := K) (R := R) (V := Lie.vectorScheme G) (U := lieRegular p b) y
    (fun he => hn (by rintro _ ⟨t, rfl⟩; exact he t))
  obtain ⟨Ω, fΩ, aΩ, cΩ, i, z, hz⟩ := h (K := K) p hc b hb R _ hn'
  exact ⟨Ω, fΩ, aΩ, cΩ, i, liftFlag (G := G) i g z, fixed_lift p b a i g z x y hg hy hz,
    fun w => no_descent p b i g w z hz⟩

end Reduction
end SpringerFlag
open SpringerFlag

set_option maxHeartbeats 2600000 in
theorem springerMovingFlag : SpringerMovingFlagStatement.{u} := by
  intro h k K _ _ _ _ _ _ G _ p hc b hb χ hχ ε hε a _ _ R _ _ x hx
  let D := springerDatum p b ε a
  let F := D.fibre.toFunctor
  let := b
  have hu : HiggsPair.StableOpen G (V := Lie.vectorScheme G) (lieRegular p b) :=
    (regularOrbit k G p hc b hb χ hχ ε hε).2.invariant
  let := D.action
  have hU : HiggsPair.StableOpen ((baseChange (springerDiscStructure k K)).obj G)
      D.regular (V := D.V) :=
    HiggsPair.StableOpen.pullback (lieRegular p b) hu (springerDiscStructure k K)
  have : IsSeparated D.V.hom := by
    change IsSeparated (pullback.snd (Lie.vectorScheme G).hom (springerDiscStructure k K))
    infer_instance
  let L := AlgebraicClosure R
  let r : R →ₐ[K] L := IsScalarTower.toAlgHom K R L
  have hn := reflect_open (D.regular_open hU) (Field.toIsField R) x (CommAlgCat.ofHom r) hx
  obtain ⟨Ω, fΩ, aΩ, cΩ, i, g, hg, hnd⟩ := move_closed (R := L) p b a h hc hb hU _ hn
  refine ⟨Ω, fΩ, aΩ, cΩ, i.comp r, g, ?_, ?_⟩
  · change FixedAbove p b a ε (F.map (CommAlgCat.ofHom r ≫ CommAlgCat.ofHom i) x) g
    rw [F.map_comp, ConcreteCategory.comp_apply]
    exact hg
  · intro E j he ha w
    obtain ⟨l, hl⟩ := factor_field r i E j he ha
    have e : CommAlgCat.ofHom E.val = CommAlgCat.ofHom l ≫ CommAlgCat.ofHom i := by
      rw [hl]; rfl
    rw [e, (loops G K).map_comp, GrpCat.comp_apply]
    exact hnd _

end Langlands.Ngo.Local
