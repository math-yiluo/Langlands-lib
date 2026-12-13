import Langlands.BaseChange.Unitary.SimilitudeCentralizerDescent
import Langlands.BaseChange.Unitary.SimilitudeNormCentralizer
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Global.FiniteCompletionUnramified
import Langlands.GroupScheme.AffinePointClosedImmersion

/-! # Centralizer comparisons for geometric conjugacy and cyclic norm matching -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

local notation "P" => CommAlgCat.of k F
local notation "Q" => CommAlgCat.of k (AlgebraicClosure F)
local notation "lift" => geometricPointMap (k := k) (F := F)
local notation "act" => geometricCoefficientAction (k := k) (F := F)
local notation "B" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap k F)) G
local notation "bc" => affinePointsBaseChangeMulEquiv k F

theorem affinePointsTarget_identity (A : CommAlgCat (CommRingCat.of k)) :
    G.affinePointsTarget (𝟙 G) A = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro a
  exact Category.comp_id a

theorem commute_of_same_torus {A : Type} [CommRing A] [Algebra F A] [Algebra k A]
    [IsScalarTower k F A] {g : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t) {a b : G.affinePoints (CommAlgCat.of k A)}
    (ha : Commute a (G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F A).restrictScalars k)) g))
    (hb : Commute b (G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F A).restrictScalars k)) g)) :
    Commute a b := by
  let e := bc A G
  have hg := affinePointsBaseChangeMulEquiv_naturality k F F A G (Algebra.ofId F A) g
  have hmem {z : G.affinePoints (CommAlgCat.of k A)}
      (hz : Commute z
        (G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F A).restrictScalars k)) g)) :
      e z ∈ (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F A)).range := by
    rw [ht.2.2 (CommAlgCat.of F A), twistedCentralizer_id,
      Subgroup.mem_centralizer_singleton_iff, hg]
    exact (hz.map e).eq
  obtain ⟨a', ha'⟩ := hmem ha
  obtain ⟨b', hb'⟩ := hmem hb
  let : CommGroup (GroupScheme.affinePoints T.toGrp (CommAlgCat.of F A)) := Hom.commGroup
  have h := (Commute.all a' b').map (GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F A))
  rw [ha', hb'] at h
  exact e.injective (by simpa only [map_mul] using h.eq)

private def centralizerCongr {X : Type} [Group X] [TopologicalSpace X]
    {θ ψ : X →* X} (h : θ = ψ) (x : X) :
    twistedCentralizer θ x ≃ₜ* twistedCentralizer ψ x :=
  h ▸ ContinuousMulEquiv.refl _

@[simp] private theorem centralizerCongr_val {X : Type} [Group X] [TopologicalSpace X]
    {θ ψ : X →* X} (h : θ = ψ) (x : X) (a : twistedCentralizer θ x) :
    (centralizerCongr h x a).val = a.val := by
  subst ψ
  rfl

section Comparison

variable [IsAffine G.X.left] [IsAffine H.X.left]
  [CharZero F] [TopologicalSpace F]
  [TopologicalSpace (AlgebraicClosure F)] [IsTopologicalRing (AlgebraicClosure F)]

private local instance centralizerTestTopology (A : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (A.affinePoints P) :=
  A.affinePointsTopologicalSpace P

private local instance centralizerGeometricTopology (A : GroupScheme (Spec (CommRingCat.of k))) :
    TopologicalSpace (A.affinePoints Q) :=
  A.affinePointsTopologicalSpace Q

private local instance centralizerGeometricGroup (A : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine A.X.left] : IsTopologicalGroup (A.affinePoints Q) :=
  A.affinePointsIsTopologicalGroup Q

omit [IsAffine G.X.left] [CharZero F] [TopologicalSpace F] in
/-- The comparison before descent is equivariant on the full geometric centralizers. -/
theorem exists_geometricCentralizerEquiv_of_stableOrderedNorm
    (j : G ⟶ H) (τ : Aut H) (d : ℕ)
    (hj : IsEmbedding (G.affinePointsTarget j Q))
    (hτ : ∀ z, ((H.affinePointsTarget τ.asIso.hom Q)^[d]) z = z)
    (hfix : ∀ z, z ∈ Set.range (G.affinePointsTarget j Q) ↔
      H.affinePointsTarget τ.asIso.hom Q z = z)
    {g : G.affinePoints P} {u : H.affinePoints P}
    (hgu : IsSimilitudeStableNorm j τ d g u)
    (hcomm : ∀ a b, Commute a (G.affinePointsTarget j Q (lift G g)) →
      Commute b (G.affinePointsTarget j Q (lift G g)) → Commute a b) :
    ∃ (e : twistedCentralizer (MonoidHom.id _) (lift G g) ≃ₜ*
        twistedCentralizer (H.affinePointsTarget τ.asIso.hom Q) (lift H u)) (c : H.affinePoints Q),
      c⁻¹ * lift H (G.affinePointsTarget j P g) * c =
        lift H (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom P) d u) ∧
      (∀ a, (e a).val = c⁻¹ * G.affinePointsTarget j Q a.val * c) ∧
      ∀ σ (a a' : twistedCentralizer (MonoidHom.id _) (lift G g)), a'.val = act G σ a.val → (e a').val = act H σ (e a).val := by
  let jP := G.affinePointsTarget j P
  let jQ := G.affinePointsTarget j Q
  let τP := H.affinePointsTarget τ.asIso.hom P
  let τQ := H.affinePointsTarget τ.asIso.hom Q
  have hn := map_similitudeOrderedNorm τP τQ (lift H)
    (geometricPointMap_target τ.asIso.hom) d u
  obtain ⟨c₀, -, hc₀⟩ := hgu
  change c₀⁻¹ * lift H (similitudeOrderedNorm τP d u) * c₀ = lift H (jP g) at hc₀
  let c := c₀⁻¹
  have hc : c⁻¹ * jQ (lift G g) * c = similitudeOrderedNorm τQ d (lift H u) := by
    rw [← geometricPointMap_target, ← hn, ← hc₀]
    dsimp [c]
    group
  obtain ⟨eΩ, heΩ⟩ := exists_centralizerEquiv_of_orderedNorm jQ hj τQ d hτ hfix hc hcomm
  refine ⟨eΩ, c, ?_, heΩ, ?_⟩
  · rw [geometricPointMap_target, hc, hn]
  · intro σ a a' ha'
    rw [heΩ, heΩ, ha']
    rw [map_mul, map_mul, map_inv, geometricCoefficientAction_target]
    have hcσ : (act H σ c)⁻¹ * jQ (lift G g) * act H σ c =
        similitudeOrderedNorm τQ d (lift H u) := by
      rw [← hn]
      have h := congrArg (act H σ) hc
      rw [← hn, geometricCoefficientAction_lift, map_mul, map_mul, map_inv,
        geometricCoefficientAction_target, geometricCoefficientAction_lift] at h
      exact h
    have ha : Commute (act G σ a.val) (lift G g) := by
      rw [← ha']
      exact Subgroup.mem_centralizer_singleton_iff.mp
        (show a'.val ∈ Subgroup.centralizer {lift G g} from
          (twistedCentralizer_id (lift G g)).le a'.property)
    exact conj_eq_on_commutativeCentralizer hc hcσ (Commute.map ha jQ) hcomm

/-- Geometric norm conjugacy induces a continuous comparison of the actual
centralizers when the diagonal is the fixed subgroup and its regular
centralizer is commutative. -/
theorem exists_centralizerEquiv_of_stableOrderedNorm
    (hF : IsInducing (algebraMap F (AlgebraicClosure F))) (j : G ⟶ H) (τ : Aut H) (d : ℕ)
    (hj : IsEmbedding (G.affinePointsTarget j Q))
    (hτ : ∀ z, ((H.affinePointsTarget τ.asIso.hom Q)^[d]) z = z)
    (hfix : ∀ z, z ∈ Set.range (G.affinePointsTarget j Q) ↔
      H.affinePointsTarget τ.asIso.hom Q z = z)
    {g : G.affinePoints P} {u : H.affinePoints P}
    (hgu : IsSimilitudeStableNorm j τ d g u)
    (hcomm : ∀ a b, Commute a (G.affinePointsTarget j Q (lift G g)) →
      Commute b (G.affinePointsTarget j Q (lift G g)) → Commute a b) :
    ∃ (e : twistedCentralizer (MonoidHom.id _) g ≃ₜ*
        twistedCentralizer (H.affinePointsTarget τ.asIso.hom P) u) (c : H.affinePoints Q),
      c⁻¹ * lift H (G.affinePointsTarget j P g) * c =
        lift H (similitudeOrderedNorm (H.affinePointsTarget τ.asIso.hom P) d u) ∧
      ∀ a : twistedCentralizer (MonoidHom.id _) g,
        c⁻¹ * lift H (G.affinePointsTarget j P a.val) * c = lift H (e a).val := by
  let jQ := G.affinePointsTarget j Q
  obtain ⟨eΩ, c, hc, heΩ, equiv⟩ :=
    exists_geometricCentralizerEquiv_of_stableOrderedNorm j τ d hj hτ hfix hgu hcomm
  have hidP := affinePointsTarget_identity (G := G) P
  have hidQ := affinePointsTarget_identity (G := G) Q
  let fΩ := (centralizerCongr hidQ (lift G g)).trans eΩ
  have hfΩ (a : twistedCentralizer (G.affinePointsTarget (𝟙 G) Q) (lift G g)) :
      (fΩ a).val = c⁻¹ * jQ a.val * c := by
    change (eΩ (centralizerCongr hidQ _ a)).val = _
    rw [heΩ, centralizerCongr_val]
  obtain ⟨e, he⟩ := exists_centralizerEquiv_of_geometric (𝟙 G) τ.asIso.hom g u hF fΩ (by
    intro σ a
    apply Subtype.ext
    rw [centralizerCoefficientAction_val]
    refine equiv σ (centralizerCongr hidQ _ a)
      (centralizerCongr hidQ _ (centralizerCoefficientAction (𝟙 G) g σ a)) ?_
    rw [centralizerCongr_val, centralizerCoefficientAction_val, centralizerCongr_val])
  let f := (centralizerCongr hidP.symm g).trans e
  refine ⟨f, c, hc, ?_⟩
  · intro a
    have h := congrArg Subtype.val (he (centralizerCongr hidP.symm g a))
    rw [centralizerPointMap_val, hfΩ, centralizerPointMap_val, centralizerCongr_val] at h
    change _ = lift H (e (centralizerCongr hidP.symm g a)).val
    rw [geometricPointMap_target, h]

/-- Stable conjugacy transports a torus centralizer by geometric conjugation. -/
theorem exists_centralizerEquiv_of_similitudeStablyConjugate
    (hF : IsInducing (algebraMap F (AlgebraicClosure F)))
    {g x : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t)
    (hx : SimilitudeStablyConjugate g x) :
    ∃ (e : twistedCentralizer (MonoidHom.id _) g ≃ₜ*
        twistedCentralizer (MonoidHom.id _) x) (c : G.affinePoints Q),
      c⁻¹ * lift G g * c = lift G x ∧
      ∀ a : twistedCentralizer (MonoidHom.id _) g,
        c⁻¹ * lift G a.val * c = lift G (e a).val := by
  have hidP := affinePointsTarget_identity (G := G) P
  have hidQ := affinePointsTarget_identity (G := G) Q
  let τ : Aut G := 1
  have hτP : G.affinePointsTarget τ.asIso.hom P = MonoidHom.id _ := hidP
  have hτQ : G.affinePointsTarget τ.asIso.hom Q = MonoidHom.id _ := hidQ
  have hj : IsEmbedding (G.affinePointsTarget (𝟙 G) Q) := by
    rw [hidQ]
    exact IsEmbedding.id
  have hperiod : ∀ z, ((G.affinePointsTarget τ.asIso.hom Q)^[1]) z = z := by
    rw [hτQ]
    intro z
    rfl
  have hfix : ∀ z, z ∈ Set.range (G.affinePointsTarget (𝟙 G) Q) ↔
      G.affinePointsTarget τ.asIso.hom Q z = z := by
    rw [hτQ, hidQ]
    simp
  have hgu : IsSimilitudeStableNorm (𝟙 G) τ 1 g x := by
    unfold IsSimilitudeStableNorm
    rw [hτP, hidP]
    simpa only [similitudeOrderedNorm_succ, similitudeOrderedNorm_zero,
      MonoidHom.id_apply, Function.iterate_zero_apply, one_mul, SimilitudeStablyConjugate] using
      (IsTwistedConjugate.symm (θ := MonoidHom.id _) hx)
  have hcomm : ∀ a b, Commute a (G.affinePointsTarget (𝟙 G) Q (lift G g)) →
      Commute b (G.affinePointsTarget (𝟙 G) Q (lift G g)) → Commute a b := by
    rw [hidQ]
    exact fun a b ha hb => commute_of_same_torus ht ha hb
  obtain ⟨e, c, hc, he⟩ :=
    exists_centralizerEquiv_of_stableOrderedNorm hF (𝟙 G) τ 1 hj hperiod hfix hgu hcomm
  refine ⟨e.trans (centralizerCongr hτP x), c, ?_, ?_⟩
  · simpa only [hτP, hidP, similitudeOrderedNorm_succ, similitudeOrderedNorm_zero,
      MonoidHom.id_apply, Function.iterate_zero_apply, one_mul] using hc
  · intro a
    change _ = lift G (centralizerCongr hτP x (e a)).val
    simpa only [hidP, MonoidHom.id_apply, centralizerCongr_val] using he a

section Weil

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
  [LocallyOfFiniteType G.X.hom]

local notation "W" => weilGroup k L G
local notation "J" => AffineWeil.unit k L G
local notation "action" => AffineWeil.unitGaloisAction k L G

theorem unitGalois_iterate (σ : L ≃ₐ[k] L) (A : CommAlgCat (CommRingCat.of k))
    (m : ℕ) (x : GroupScheme.affinePoints W A) :
    ((GroupScheme.affinePointsTarget W (action σ) A)^[m]) x =
      GroupScheme.affinePointsTarget W (action (σ ^ m)) A x := by
  apply (AffineWeil.unitGroundPointsEquiv k L G A).injective
  rw [AffineWeil.unitGaloisAction_groundPoints]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', AffineWeil.unitGaloisAction_groundPoints, ih,
      pow_succ', TensorGaloisPoint.conjugate_mul]

private theorem unitGalois_fixed (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    (A : CommAlgCat (CommRingCat.of k)) (x : GroupScheme.affinePoints W A) :
    x ∈ Set.range (G.affinePointsTarget J A) ↔
      GroupScheme.affinePointsTarget W (action σ) A x = x := by
  let : IsGalois k L := hσ.isGalois_and_zpowers.1
  rw [AffineWeil.mem_range_unit_iff_galois_fixed]
  refine ⟨fun h => h σ, fun h ρ => ?_⟩
  obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.2
    (hσ.isGalois_and_zpowers.2 ρ)
  rw [← hm, ← unitGalois_iterate]
  clear hm ρ
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h]

omit [CharZero F] [TopologicalSpace F]
  [TopologicalSpace (AlgebraicClosure F)] [IsTopologicalRing (AlgebraicClosure F)] in
theorem commute_geometric_unit_of_torus {g : G.affinePoints P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t) {a b : GroupScheme.affinePoints W Q}
    (ha : Commute a (G.affinePointsTarget J Q (lift G g)))
    (hb : Commute b (G.affinePointsTarget J Q (lift G g))) : Commute a b := by
  let Ω := AlgebraicClosure F
  let E := L ⊗[k] Ω
  let r : Ω →ₐ[k] E := Algebra.TensorProduct.includeRight
  let : Algebra F E := (r.toRingHom.comp (algebraMap F Ω)).toAlgebra
  let : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E x = r (algebraMap F Ω (algebraMap k F x))
    rw [← IsScalarTower.algebraMap_apply k F Ω, r.commutes]
  let e := AffineWeil.unitGroundPointsEquiv k L G Q
  have he : e (G.affinePointsTarget J Q (lift G g)) =
      G.affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F E).restrictScalars k)) g := by
    rw [AffineWeil.unitGroundPointsEquiv_unit]
    change G.affinePointMap (CommAlgCat.ofHom r) (lift G g) = _
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    rfl
  apply e.injective
  rw [map_mul, map_mul]
  have ha' := ha.map e
  have hb' := hb.map e
  rw [he] at ha' hb'
  exact (commute_of_same_torus ht ha' hb').eq

omit [CharZero F] [TopologicalSpace F] [IsTopologicalRing (AlgebraicClosure F)] in
private theorem weil_geometric_embedding_period (σ : L ≃ₐ[k] L) (d : ℕ)
    (hσ : IsCyclicAlgebra σ d) :
    IsEmbedding (G.affinePointsTarget J Q) ∧ ∀ z : GroupScheme.affinePoints W Q,
      ((GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Q)^[d]) z = z := by
  let : IsClosedImmersion (J).hom.hom.left := AffineWeil.isClosedImmersion_unit_of_field k L G
  have hj : IsEmbedding (G.affinePointsTarget J Q) :=
    GroupScheme.isEmbedding_affinePointsTarget G W Q J
  have hp (z : GroupScheme.affinePoints W Q) :
      ((GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Q)^[d]) z = z := by
    rw [unitGaloisAut_hom, unitGalois_iterate, hσ.pow_eq_one, unitGaloisAction_one,
      affinePointsTarget_identity]
    rfl
  exact ⟨hj, hp⟩

omit [CharZero F] [TopologicalSpace F] in
/-- Geometric centralizers in a cyclic norm pair agree as groups with Galois action. -/
theorem exists_geometricCentralizerEquiv_of_similitudeStableNorm
    (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : G.affinePoints P} {u : GroupScheme.affinePoints W P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t)
    (hgu : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g u) :
    ∃ e : twistedCentralizer (MonoidHom.id _) (lift G g) ≃*
        twistedCentralizer (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Q)
          (lift W u),
      ∀ σ (a a' : twistedCentralizer (MonoidHom.id _) (lift G g)),
        a'.val = act G σ a.val → (e a').val = act W σ (e a).val := by
  obtain ⟨hj, hp⟩ := weil_geometric_embedding_period (F := F) (G := G) σ d hσ
  obtain ⟨e, _, _, _, he⟩ :=
    exists_geometricCentralizerEquiv_of_stableOrderedNorm (G := G) (H := W)
      J (unitGaloisAut k L G σ) d hj hp (unitGalois_fixed σ d hσ Q)
      hgu (fun _ _ => commute_geometric_unit_of_torus ht)
  exact ⟨e.toMulEquiv, he⟩

set_option maxHeartbeats 800000 in
/-- A stable norm pair for cyclic Weil restriction has geometrically induced
isomorphic centralizers over the test field. -/
theorem exists_centralizerEquiv_of_similitudeStableNorm
    (hF : IsInducing (algebraMap F (AlgebraicClosure F)))
    (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : G.affinePoints P} {u : GroupScheme.affinePoints W P}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ B}
    (ht : IsSimilitudeCentralizerTorus (bc F G g) t)
    (hgu : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g u) :
    ∃ (e : twistedCentralizer (MonoidHom.id _) g ≃ₜ*
        twistedCentralizer (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom P) u)
        (c : GroupScheme.affinePoints W Q),
      c⁻¹ * lift W (G.affinePointsTarget J P g) * c =
        lift W (similitudeOrderedNorm
          (GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom P) d u) ∧
      ∀ a : twistedCentralizer (MonoidHom.id _) g,
        c⁻¹ * lift W (G.affinePointsTarget J P a.val) * c = lift W (e a).val := by
  obtain ⟨hj, hp⟩ := weil_geometric_embedding_period (F := F) (G := G) σ d hσ
  exact exists_centralizerEquiv_of_stableOrderedNorm (G := G) (H := W)
    hF J (unitGaloisAut k L G σ) d hj hp (unitGalois_fixed σ d hσ Q)
    hgu (fun _ _ => commute_geometric_unit_of_torus ht)

end Weil

end Comparison

section FinitePlace

variable [NumberField k] (v : Langlands.Global.FinitePlace k)

local notation "Fv" => FiniteCompletion k v
local notation "Gv" => PlaceGroupPoints k G (Sum.inr v)
local notation "Ωv" => AlgebraicClosure Fv
local notation "Qv" => CommAlgCat.of k Ωv
local notation "liftv" => geometricPointMap (k := k) (F := Fv)

local instance finitePlaceClosureNorm : NontriviallyNormedField Ωv :=
  @spectralNorm.nontriviallyNormedField Fv (FiniteCompletion.unramifiedBaseNormedField v)
    Ωv inferInstance inferInstance inferInstance
    (FiniteCompletion.unramifiedBase_ultrametric v) (FiniteCompletion.unramifiedBase_complete v)

theorem inducing_algebraMap_finitePlaceClosure : IsInducing (algebraMap Fv Ωv) := by
  have h : @IsInducing Fv Ωv
      (FiniteCompletion.unramifiedBaseNormedField v).toNormedField.toUniformSpace.toTopologicalSpace
      inferInstance (algebraMap Fv Ωv) := by
    let : NormedField Fv := (FiniteCompletion.unramifiedBaseNormedField v).toNormedField
    let : NormedField Ωv := (finitePlaceClosureNorm v).toNormedField
    let : NormedAlgebra Fv Ωv :=
      @spectralNorm.normedAlgebra Fv (FiniteCompletion.unramifiedBaseNormedField v)
        Ωv inferInstance inferInstance inferInstance
        (FiniteCompletion.unramifiedBase_ultrametric v) (FiniteCompletion.unramifiedBase_complete v)
    exact (algebraMap_isometry Fv Ωv).isEmbedding.isInducing
  rw [FiniteCompletion.unramifiedBase_topology v] at h
  exact h

variable [IsAffine G.X.left] (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

/-- The geometric comparison acts on ordinary centralizers at the actual finite place. -/
theorem exists_centralizerEquiv_of_similitudeStablyConjugateAt
    {g x : Gv} {elliptic : Bool} (hg : IsSimilitudeRegularAt i v elliptic g)
    (hx : SimilitudeStablyConjugate g x) :
    ∃ (e : twistedCentralizer (MonoidHom.id _) g ≃ₜ*
        twistedCentralizer (MonoidHom.id _) x) (c : G.affinePoints Qv),
      c⁻¹ * liftv G g * c = liftv G x ∧
      ∀ a : twistedCentralizer (MonoidHom.id _) g,
        c⁻¹ * liftv G a.val * c = liftv G (e a).val := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg
  exact exists_centralizerEquiv_of_similitudeStablyConjugate
    (inducing_algebraMap_finitePlaceClosure v) ht hx

variable {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]
  [LocallyOfFiniteType G.X.hom]

local notation "W" => weilGroup k L G
local notation "Wv" => PlaceGroupPoints k W (Sum.inr v)
local notation "J" => AffineWeil.unit k L G
local notation "Pv" => placeCompletion k (Sum.inr v)

/-- The geometric norm comparison acts on twisted centralizers at the actual finite place. -/
theorem exists_centralizerEquiv_of_similitudeStableNormAt
    (σ : L ≃ₐ[k] L) (d : ℕ) (hσ : IsCyclicAlgebra σ d)
    {g : Gv} {u : Wv} {elliptic : Bool} (hg : IsSimilitudeRegularAt i v elliptic g)
    (hgu : IsSimilitudeStableNorm J (unitGaloisAut k L G σ) d g u) :
    let θ := GroupScheme.affinePointsTarget W (unitGaloisAut k L G σ).asIso.hom Pv
    ∃ (e : twistedCentralizer (MonoidHom.id _) g ≃ₜ* twistedCentralizer θ u)
        (c : GroupScheme.affinePoints W Qv),
      c⁻¹ * liftv W (G.affinePointsTarget J Pv g) * c =
        liftv W (similitudeOrderedNorm θ d u) ∧
      ∀ a : twistedCentralizer (MonoidHom.id _) g,
        c⁻¹ * liftv W (G.affinePointsTarget J Pv a.val) * c = liftv W (e a).val := by
  let : CharZero Fv := Algebra.charZero_of_charZero k Fv
  obtain ⟨_, _, _, ht, _⟩ := hg
  exact exists_centralizerEquiv_of_similitudeStableNorm
    (inducing_algebraMap_finitePlaceClosure v) σ d hσ ht hgu

end FinitePlace

end Langlands.BaseChange.Unitary
