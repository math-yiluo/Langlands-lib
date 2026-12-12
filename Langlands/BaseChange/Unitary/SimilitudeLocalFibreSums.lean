import Langlands.BaseChange.Unitary.SimilitudeNormParameter
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.GroupScheme.AffinePointFiniteCoordinates

/-! # Independence of representatives in regular local fibre sums -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private theorem transportedConjugation_eq {Y : Type} [Group Y] {p a c d q n n' : Y}
    (hc : c⁻¹ * p * c = n) (hd : d⁻¹ * p * d = n') (hq : n' = q⁻¹ * n * q)
    (h : ∀ b : Y, Commute b p → Commute b a) :
    q⁻¹ * (c⁻¹ * a * c) * q = d⁻¹ * a * d := by
  let w := c * q * d⁻¹
  have hw : w⁻¹ * p * w = p := calc
    w⁻¹ * p * w = d * (q⁻¹ * (c⁻¹ * p * c) * q) * d⁻¹ := by dsimp [w]; group
    _ = p := by rw [hc, ← hq, ← hd]; group
  have hwp : Commute w p := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hw
    exact hw.symm
  have hwa : w⁻¹ * a * w = a := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    exact (h w hwp).eq.symm
  calc
    q⁻¹ * (c⁻¹ * a * c) * q = d⁻¹ * (w⁻¹ * a * w) * d := by dsimp [w]; group
    _ = d⁻¹ * a * d := by rw [hwa]

private theorem transportedParameter_eq {X Y : Type} [Group X] [Group Y]
    (liftPoint : X →* Y) {x y q : X} {p c d : Y}
    (hc : c⁻¹ * p * c = liftPoint x) (hd : d⁻¹ * p * d = liftPoint y)
    (hq : y = q⁻¹ * x * q) :
    d⁻¹ * p * d = (liftPoint q)⁻¹ * (c⁻¹ * p * c) * liftPoint q :=
  hd.trans ((congrArg liftPoint hq).trans (by rw [map_mul, map_mul, map_inv, hc]))

private theorem value_twistedConj_eq
    {X Y U : Type} [Group X] [Group Y] [Group U] [TopologicalSpace U]
    [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {θ : X →* X} (hθ : Continuous θ) {mu : Measure X}
    (m : SimilitudeLocalOrbitalMeasures θ mu) (f : X → ℂ) {u v q : X}
    (hq : twistedConj θ q u = v)
    (liftPoint : X →* Y) (hliftPoint : Function.Injective liftPoint) (p : Y)
    (a : U → Y) (ha : ∀ (z : U) (b : Y), Commute b p → Commute b (a z))
    (e : U ≃ₜ* twistedCentralizer θ u) (e' : U ≃ₜ* twistedCentralizer θ v)
    (c d : Y) (hc : ∀ z, c⁻¹ * a z * c = liftPoint (e z).val)
    (hd : ∀ z, d⁻¹ * a z * d = liftPoint (e' z).val)
    (hn : d⁻¹ * p * d = (liftPoint q)⁻¹ * (c⁻¹ * p * c) * liftPoint q)
    (muT : Measure U) (hm : Measure.map e muT = m.centralizer u)
    (hm' : Measure.map e' muT = m.centralizer v) :
    m.value f u = m.value f v := by
  subst v
  let E := Langlands.BaseChange.twistedCentralizerConj θ u q
  have he : (e' : U → _) = E ∘ e := by
    funext z
    apply Subtype.ext
    apply hliftPoint
    change liftPoint (e' z).val = liftPoint (E (e z)).val
    rw [Langlands.BaseChange.twistedCentralizerConj_apply_coe, map_mul, map_mul, map_inv,
      ← hc, ← hd]
    exact (transportedConjugation_eq rfl rfl hn (ha z)).symm
  have hmu : m.centralizer (twistedConj θ q u) = Measure.map E (m.centralizer u) := by
    have hE : Measurable (E : _ → _) := E.continuous.measurable
    have heM : Measurable (e : _ → _) := e.continuous.measurable
    rw [← hm', he, ← Measure.map_map hE heM, hm]
  let := m.haar
  let := m.rightInvariant
  let := m.centralizerHaar (twistedConj θ q u)
  let := m.centralizerRightInvariant u
  let := m.centralizerRightInvariant (twistedConj θ q u)
  have hmap := Langlands.BaseChange.isCompatible_map_twistedConj θ u q
    (m.centralizer u) (m.centralizer (twistedConj θ q u)) mu hmu _ (m.compatible u)
  have heq := IsCompatible.unique (Langlands.TraceFormula.isClosed_twistedCentralizer θ hθ _)
    (m.compatible (twistedConj θ q u)) hmap
  unfold SimilitudeLocalOrbitalMeasures.value
  rw [heq]
  exact (Langlands.BaseChange.twistedOrbitalIntegral_map_conj θ u q (m.quotient u) f).2.symm

private theorem sum_values_eq
    {X : Type} [Group X] {θ : X →* X} {p : X → Prop}
    (a b : SimilitudeFibreRepresentatives θ p) (f : X → ℂ)
    (h : ∀ x y, p x → p y → IsTwistedConjugate ⊤ θ x y → f x = f y) :
    ∑ i, f (a.point i) = ∑ i, f (b.point i) := by
  classical
  choose fn hfn using fun i => b.covers _ (a.mem_fibre i)
  choose gn hgn using fun j => a.covers _ (b.mem_fibre j)
  let e : Fin a.count ≃ Fin b.count :=
    { toFun := fn
      invFun := gn
      left_inv := fun i => a.distinct _ _ ((hgn (fn i)).trans (hfn i))
      right_inv := fun j => b.distinct _ _ ((hfn (gn j)).trans (hgn j)) }
  exact Fintype.sum_equiv e _ _ fun i =>
    h _ _ (a.mem_fibre i) (b.mem_fibre (fn i)) (hfn i).symm

section Coefficients

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G : GroupScheme (Spec (CommRingCat.of k))}

private theorem geometricPointMap_injective [IsAffine G.X.left] :
    Function.Injective (geometricPointMap (k := k) (F := F) G) := by
  intro x y h
  apply G.affinePointEvaluation_injective
  funext a
  apply (algebraMap F (AlgebraicClosure F)).injective
  exact (G.affinePointEvaluation_map _ x a).symm.trans
    ((congrArg (fun z => G.affinePointEvaluation _ z a) h).trans
      (G.affinePointEvaluation_map _ y a))

private theorem commute_of_centralizer_baseChange
    {A : Type} [CommRing A] [Algebra k A] [Algebra F A] [IsScalarTower k F A]
    {g z : G.affinePoints (CommAlgCat.of k F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G g) t)
    (hz : Commute z g) (b : G.affinePoints (CommAlgCat.of k A)) :
    let m := G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F A).restrictScalars k))
    Commute b (m g) → Commute b (m z) := by
  intro m hb
  let J := (GroupScheme.baseChange (Spec.algebraMap k F)).obj G
  let e := affinePointsBaseChangeMulEquiv k F A G
  have he := (affinePointsBaseChangeMulEquiv_naturality k F F A G (Algebra.ofId F A) g).symm
  have hm (x : G.affinePoints (CommAlgCat.of k A)) (hx : Commute x (m g)) :
      e x ∈ twistedCentralizer (MonoidHom.id _) (J.affinePointMap
        (CommAlgCat.ofHom (Algebra.ofId F A)) (affinePointsBaseChangeMulEquiv k F F G g)) := by
    change (e x)⁻¹ * _ * e x = _
    rw [← he, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact (hx.map e).eq.symm
  exact (commute_of_regularCentralizer ht (CommAlgCat.of F A)
    (hm b hb) (hm (m z) (hz.map m))).of_map e.injective

private theorem commute_geometric_unit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
    {g z : G.affinePoints (CommAlgCat.of k F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {t : T.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap k F)).obj G}
    (ht : IsSimilitudeCentralizerTorus (affinePointsBaseChangeMulEquiv k F F G g) t)
    (hz : Commute z g) :
    let Ω := AlgebraicClosure F
    let H := AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
    let d : G.affinePoints (CommAlgCat.of k F) →* H.affinePoints (CommAlgCat.of k F) :=
      G.affinePointsTarget (AffineWeil.unit k L G) (CommAlgCat.of k F)
    let liftPoint := geometricPointMap (k := k) (F := F) H
    ∀ b : H.affinePoints (CommAlgCat.of k Ω),
      Commute b (liftPoint (d g)) → Commute b (liftPoint (d z)) := by
  intro Ω H d liftPoint b hb
  let A := L ⊗[k] Ω
  let : Algebra F A :=
    (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap F Ω)).toAlgebra
  let : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq fun r =>
    ((Algebra.TensorProduct.includeRight : Ω →ₐ[k] A).commutes r).symm
  let E := AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k Ω)
  let ext := G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F A).restrictScalars k))
  have hE (x : G.affinePoints (CommAlgCat.of k F)) : E (liftPoint (d x)) = ext x := by
    have hnat :
        G.affinePointsTarget (AffineWeil.unit k L G) (CommAlgCat.of k Ω) (geometricPointMap G x) =
          liftPoint (d x) :=
      DFunLike.congr_fun (G.affinePointsTarget_naturality (AffineWeil.unit k L G)
        (CommAlgCat.ofHom ((Algebra.ofId F Ω).restrictScalars k))) x
    rw [← hnat]
    change AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k Ω)
      (G.affinePointsTarget (AffineWeil.unit k L G) (CommAlgCat.of k Ω) (geometricPointMap G x)) = _
    rw [AffineWeil.unitGroundPointsEquiv_unit]
    change G.affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : Ω →ₐ[k] A)) (geometricPointMap G x) = _
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    rfl
  have hgb : Commute (E b) (ext g) := hE g ▸ hb.map E
  have hzb : Commute (E b) (ext z) := commute_of_centralizer_baseChange ht hz (E b) hgb
  have hzb' : Commute (E b) (E (liftPoint (d z))) := (hE z).symm ▸ hzb
  exact hzb'.of_map E.injective

end Coefficients

section Places

variable {k L : Type} [Field k] [NumberField k] [Field L] [Algebra k L] [FiniteDimensional k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {v : Langlands.Global.FinitePlace k}

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
local notation "Hv" => PlaceGroupPoints k (H) (Sum.inr v)
local notation "j" => AffineWeil.unit k L G
local notation "τ[" σ "]" => unitGaloisAut k L G σ
local notation "θ[" σ "]" => GroupScheme.affinePointsTarget (H) (Iso.hom (Aut.asIso (τ[σ])))
  (placeCompletion k (Sum.inr v))

private theorem ordinary_value_eq {mu : Measure Gv} {g : Gv}
    (hg : IsSimilitudeRegularAt i v false g)
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu) (f : Gv → ℂ)
    (h : ∀ x, SimilitudeStablyConjugate g x → SimilitudeOrdinaryMeasureTransport v m g x)
    {x y : Gv} (hx : SimilitudeStablyConjugate g x) (hy : SimilitudeStablyConjugate g y)
    (hxy : IsTwistedConjugate ⊤ (MonoidHom.id Gv) x y) :
    m.value f x = m.value f y := by
  obtain ⟨_, T, t, ht, _⟩ := hg
  obtain ⟨e, c, hc, hce, hm⟩ := h x hx
  obtain ⟨e', d, hd, hde, hm'⟩ := h y hy
  obtain ⟨q, _, hq⟩ := hxy
  let liftPoint : Gv →* G.affinePoints (CommAlgCat.of k (AlgebraicClosure Fv)) :=
    geometricPointMap (k := k) (F := Fv) G
  have hθ : Continuous (MonoidHom.id Gv) := continuous_id
  have hLift : Function.Injective liftPoint := geometricPointMap_injective
  have hq' : y = q⁻¹ * x * q := hq.symm
  have hConj := transportedParameter_eq liftPoint hc hd hq'
  refine value_twistedConj_eq (X := Gv) (U := twistedCentralizer (MonoidHom.id Gv) g)
    hθ m f hq liftPoint hLift (liftPoint g) (fun z => liftPoint z.val)
    ?_ e e' c d hce hde hConj (m.centralizer g) hm hm'
  intro z b hb
  have hz : z.val⁻¹ * g * z.val = g := z.property
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hz
  exact commute_of_centralizer_baseChange ht hz.symm b hb

section NormTransport

variable {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]

local notation "Jv" => PlaceGroupPoints k J (Sum.inr v)
local notation "action[" τ "]" => J.affinePointsTarget (Iso.hom (Aut.asIso τ))
  (placeCompletion k (Sum.inr v))
local notation "liftJ" => geometricPointMap (k := k) (F := Fv) J
local notation "diag[" a "]" => G.affinePointsTarget a (placeCompletion k (Sum.inr v))

omit [LocallyOfFiniteType G.X.hom] in
private theorem norm_value_eq (a : G ⟶ J) (τ : Aut J) {l : ℕ}
    (hτ : ∀ q : Jv, ((⇑action[τ])^[l]) q = q)
    {mu : Measure Gv} {mu' : Measure Jv} {g : Gv}
    (hComm : ∀ z : Gv, Commute z g → ∀ b,
      Commute b (liftJ (diag[a] g)) → Commute b (liftJ (diag[a] z)))
    (m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu)
    (m' : SimilitudeLocalOrbitalMeasures action[τ] mu') (φ : Jv → ℂ)
    (h : ∀ u : Jv, IsSimilitudeStableNorm a τ l g u →
      SimilitudeNormMeasureTransport a τ l v m m' g u)
    {u w : Jv} (hu : IsSimilitudeStableNorm a τ l g u)
    (hw : IsSimilitudeStableNorm a τ l g w) (huw : IsTwistedConjugate ⊤ action[τ] u w) :
    m'.value φ u = m'.value φ w := by
  obtain ⟨e, c, hc, hce, hm⟩ := h u hu
  obtain ⟨e', d, hd, hde, hm'⟩ := h w hw
  obtain ⟨q, _, hq⟩ := huw
  let liftPoint : Jv →* J.affinePoints (CommAlgCat.of k (AlgebraicClosure Fv)) := liftJ
  have hθ : Continuous action[τ] :=
    J.continuous_affinePointsTarget (placeCompletion k (Sum.inr v)) τ.asIso.hom
  have hLift : Function.Injective liftPoint := geometricPointMap_injective
  have hq' : similitudeOrderedNorm action[τ] l w = q⁻¹ * similitudeOrderedNorm action[τ] l u * q :=
    (congrArg (similitudeOrderedNorm action[τ] l) hq.symm).trans
      (similitudeOrderedNorm_twistedConj action[τ] l q u (hτ q))
  have hConj := transportedParameter_eq liftPoint hc hd hq'
  refine value_twistedConj_eq (X := Jv) (U := twistedCentralizer (MonoidHom.id Gv) g)
    hθ m' φ hq liftPoint hLift (liftPoint (diag[a] g)) (fun z => liftPoint (diag[a] z.val))
    ?_ e e' c d hce hde hConj (m.centralizer g) hm hm'
  intro z b hb
  have hz : z.val⁻¹ * g * z.val = g := z.property
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at hz
  exact hComm z.val hz.symm b hb

end NormTransport

/-- Local matching compares the sums for any ordinary and twisted class
representatives, using the measures of the matching system. -/
theorem SimilitudeLocalTestsMatch.sum_eq (σ : L ≃ₐ[k] L) {l : ℕ} (hσ : σ ^ l = 1)
    {mu : Measure Gv} {mu' : Measure Hv} {g : Gv}
    {m : SimilitudeLocalOrbitalMeasures (MonoidHom.id Gv) mu}
    {m' : SimilitudeLocalOrbitalMeasures θ[σ] mu'} {f : Gv → ℂ} {φ : Hv → ℂ}
    {stabilizing : Bool} (h : SimilitudeLocalTestsMatch i j τ[σ] l v m m' stabilizing f φ true)
    (hg : IsSimilitudeRegularAt i v false g)
    (a : SimilitudeFibreRepresentatives (MonoidHom.id Gv) (SimilitudeStablyConjugate g))
    (b : SimilitudeFibreRepresentatives θ[σ] (IsSimilitudeStableNorm j τ[σ] l g)) :
    ∑ s, m.value f (a.point s) = ∑ s, m'.value φ (b.point s) := by
  obtain ⟨ho, ht, a', b', heq, _⟩ := h g hg
  have hg' := hg
  obtain ⟨_, T, t, hT, _⟩ := hg'
  exact (sum_values_eq a a' (m.value f) fun _ _ => ordinary_value_eq hg m f ho).trans
    ((heq rfl).trans (sum_values_eq b' b (m'.value φ)
      fun _ _ => norm_value_eq j τ[σ] (iterate_weilGenerator σ hσ (placeCompletion k (Sum.inr v)))
        (fun _ hz => commute_geometric_unit (L := L) hT hz) m m' φ ht))

end Places

end Langlands.BaseChange.Unitary
