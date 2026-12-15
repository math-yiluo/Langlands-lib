import Langlands.BaseChange.Unitary.SimilitudeFibreCentralizerComparison
import Langlands.BaseChange.Unitary.SimilitudeGramCentralizerTransportProof
import Langlands.BaseChange.Unitary.SimilitudeGeometricCentralizers
import Langlands.BaseChange.Unitary.SimilitudeTwistedAdelicWitness
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizerFieldsProof

/-! # Centralizer comparison over rational and adelic coefficients -/
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
namespace FibreCentralizer

variable {X Y Z : Type} [Group X] [Group Y] [Group Z]

private theorem twistedEquiv (E : Y ≃* Z) (θ : Y →* Y) (θ' : Z →* Z)
    (h : ∀ a, E (θ a) = θ' (E a)) (y : Y) :
    ∃ e : twistedCentralizer θ' (E y) ≃* twistedCentralizer θ y,
      ∀ p, E (e p).val = p.val := by
  have he : (twistedCentralizer θ y).map E.toMonoidHom = twistedCentralizer θ' (E y) := by
    ext z
    obtain ⟨a, rfl⟩ := E.surjective z
    change E.toMonoidHom a ∈ (twistedCentralizer θ y).map E.toMonoidHom ↔ _
    rw [Subgroup.mem_map_iff_mem (show Function.Injective E.toMonoidHom from E.injective), mem_twistedCentralizer, mem_twistedCentralizer,
      ← E.injective.eq_iff, map_mul, map_mul, map_inv, h]
  let e := (E.subgroupMap (twistedCentralizer θ y)).trans (MulEquiv.subgroupCongr he)
  exact ⟨e.symm, fun p => congrArg Subtype.val (e.apply_symm_apply p)⟩

variable {k K P B R S : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra k P] [Algebra K P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (C : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

local notation "u[" A "]" => (s.baseChange A).underlyingUnit
local notation "m[" A "]" => (s.baseChange A).multiplier
local notation "U[" A "]" => (s.baseChange A).similitudes

include C in
private theorem commutative (R : Type) [CommRing R] [Algebra k R] :
    ∀ b c, Commute b (u[R] (s.diagonalPoints R g)) →
      Commute c (u[R] (s.diagonalPoints R g)) → Commute b c := by
  intro b c hb hc
  obtain ⟨v, rfl⟩ := exists_gramCentralizerMap_of_commute (K := k) C b hb
  obtain ⟨w, rfl⟩ := exists_gramCentralizerMap_of_commute (K := k) C c hc
  exact (Commute.all v w).map (gramCentralizerMap C)

include C in
private theorem gramEquiv (j : X →* Y) (θ : Y →* Y) (l : ℕ)
    (hj : Function.Injective j) (hf : ∀ z, z ∈ Set.range j ↔ θ z = z)
    (hp : ∀ z, θ^[l] z = z) (E : Y ≃* U[R]) (t : R →ₐ[k] R)
    (hE : ∀ z, E (θ z) = s.pointsMap t (E z)) (x : X) (y : Y)
    (hx : E (j x) = s.diagonalPoints R g) (W : (R ⊗[k] B)ˣ)
    (hw : W⁻¹ * u[R] (s.diagonalPoints R g) * W = u[R] (E (similitudeOrderedNorm θ l y)))
    (hm : m[R] (E (similitudeOrderedNorm θ l y)) = m[R] (s.diagonalPoints R g)) :
    ∃ e : twistedCentralizer (MonoidHom.id _) x ≃* twistedCentralizer θ y,
      ∀ p, u[R] (E (e p).val) = W⁻¹ * u[R] (E (j p.val)) * W ∧
        m[R] (E (e p).val) = m[R] (E (j p.val)) := by
  let i := E.toMonoidHom.comp j
  let T : U[R] →* U[R] := s.pointsMap t
  have hfix (a : U[R]) : T a = a ↔ a ∈ Set.range i := by
    obtain ⟨z, rfl⟩ := E.surjective a
    change s.pointsMap t (E z) = E z ↔ ∃ p, E (j p) = E z
    rw [← hE z]
    change E (θ z) = E z ↔ ∃ p, E (j p) = E z
    rw [E.injective.eq_iff, ← hf]
    simp only [Set.mem_range, E.injective.eq_iff]
  have hper (a : U[R]) : T^[l] a = a := by
    obtain ⟨z, rfl⟩ := E.surjective a
    exact ((Function.Semiconj.iterate_right (show Function.Semiconj E θ T from hE) l) z).symm.trans
      (congrArg E (hp z))
  have he : E (similitudeOrderedNorm θ l y) = similitudeOrderedNorm T l (E y) :=
    similitudeOrderedNorm_map E.toMonoidHom hE l y
  have hi : i x = s.diagonalPoints R g := hx
  rw [he, ← hi] at hw hm
  obtain ⟨e, h⟩ := similitudeGramCentralizerTransport (s.baseChange R) i T
    (coefficientUnits t) (Units.map t.toMonoidHom) l (E.injective.comp hj) hfix
    (fun _ => rfl) (fun _ => rfl) hper x (E y) W (by rw [hi]; exact commutative C R) hw hm
  obtain ⟨f, hfe⟩ := twistedEquiv E θ T hE y
  refine ⟨e.trans f, fun p => ?_⟩
  rw [MulEquiv.trans_apply, hfe]
  exact h p

include C in
private theorem conjugates (j : X →* Y) (θ : Y →* Y) (l : ℕ)
    (E : Y ≃* U[R]) (x : X) (y : Y) (hx : E (j x) = s.diagonalPoints R g)
    (W : (R ⊗[k] B)ˣ)
    (hw : W⁻¹ * u[R] (s.diagonalPoints R g) * W = u[R] (E (similitudeOrderedNorm θ l y)))
    (e : twistedCentralizer (MonoidHom.id _) x ≃* twistedCentralizer θ y)
    (he : ∀ p, u[R] (E (e p).val) = W⁻¹ * u[R] (E (j p.val)) * W ∧
        m[R] (E (e p).val) = m[R] (E (j p.val)))
    (E' : Z ≃* U[S]) (f : R →ₐ[k] S) (r : Y →* Z)
    (hr : ∀ z, E' (r z) = s.pointsMap f (E z))
    (c : Z) (hc : c⁻¹ * r (j x) * c = r (similitudeOrderedNorm θ l y))
    (p : twistedCentralizer (MonoidHom.id _) x) : c⁻¹ * r (j p.val) * c = r (e p).val := by
  let u := (u[S]).comp E'.toMonoidHom
  let m := (m[S]).comp E'.toMonoidHom
  have hu (z : Y) : u (r z) = coefficientUnits f (u[R] (E z)) := by
    change u[S] (E' (r z)) = _
    rw [hr]
    rfl
  have hm (z : Y) : m (r z) = Units.map f.toMonoidHom (m[R] (E z)) := by
    change m[S] (E' (r z)) = _
    rw [hr]
    rfl
  have ha : u (r (j x)) = u[S] (s.diagonalPoints S g) := by
    change u[S] (E' (r (j x))) = _
    rw [hr, hx, s.pointsMap_diagonalPoints]
  have hp : Commute p.val x := by
    have h := p.property
    rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_assoc, inv_mul_eq_iff_eq_mul] at h
    exact h.symm
  have hw' : (coefficientUnits f W)⁻¹ * u (r (j x)) * coefficientUnits f W =
      u (r (similitudeOrderedNorm θ l y)) := by
    rw [hu, hx, ← map_inv, ← map_mul, ← map_mul, hw, hu]
  have hc' := congrArg u hc
  rw [map_mul, map_mul, map_inv] at hc'
  have h := conj_eq_on_commutativeCentralizer hc' hw' (((hp.map j).map r).map u)
    (by rw [ha]; exact commutative C S)
  apply E'.injective
  apply Subtype.ext
  apply Prod.ext
  · change u (c⁻¹ * r (j p.val) * c) = u (r (e p).val)
    rw [map_mul, map_mul, map_inv, h, hu, hu, (he p).1, map_mul, map_mul, map_inv]
  · change m (c⁻¹ * r (j p.val) * c) = m (r (e p).val)
    rw [map_mul, map_mul, map_inv, mul_comm _ (m c), mul_inv_cancel_left, hm, hm, (he p).2]

variable {d : ℕ} (b : Module.Basis (Fin d) k B)
  {L : Type} [Field L] [Algebra k L] [FiniteDimensional k L]

local notation "G" => globalSimilitudeGroup b s
local notation "H" => restrictedSimilitudeGroup b s L
local notation "A[" V "]" => CommAlgCat.of k V
local notation "base[" V "]" => affinePointsEquiv b s (A[V])
local notation "upper[" V "]" => upperGramPoints b s L V
local notation "J" => (G).affinePointsTarget (AffineWeil.unit k L G) (A[R])

include C in
private theorem ordinary (x y : (G).affinePoints (A[R])) (hx : base[R] x = s.diagonalPoints R g)
    (W : (R ⊗[k] B)ˣ)
    (hw : W⁻¹ * u[R] (s.diagonalPoints R g) * W = u[R] (base[R] y))
    (hm : m[R] (base[R] y) = m[R] (s.diagonalPoints R g)) :
    HasSimilitudeCentralizerComparison (k := k) («H» := G) (R := R)
      (MonoidHom.id _) (MonoidHom.id _) 1 x y := by
  have hn : similitudeOrderedNorm (MonoidHom.id _) 1 y = y := by
    rw [similitudeOrderedNorm_succ, similitudeOrderedNorm_zero, one_mul]
    rfl
  have hf (z : (G).affinePoints (A[R])) :
      z ∈ Set.range (MonoidHom.id _) ↔ MonoidHom.id _ z = z :=
    ⟨fun _ => rfl, fun _ => ⟨z, rfl⟩⟩
  obtain ⟨e, he⟩ := gramEquiv C (MonoidHom.id _) (MonoidHom.id _) 1 Function.injective_id
    hf (fun _ => rfl) (base[R]) (AlgHom.id k R)
    (fun z => (DFunLike.congr_fun (s.pointsMap_id) (base[R] z)).symm) x y hx W
    (by rw [hn]; exact hw) (by rw [hn]; exact hm)
  refine ⟨e, ?_⟩
  intro S _ _ f r
  exact conjugates C (MonoidHom.id _) (MonoidHom.id _) 1 (base[R]) x y hx W
    (by rw [hn]; exact hw) e he (base[S]) f r
    (affinePointsEquiv_naturality b s (CommAlgCat.ofHom f))

private theorem weil_fixed {G₀ : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine G₀.X.left] [LocallyOfFiniteType G₀.X.hom]
    {σ : L ≃ₐ[k] L} {l : ℕ} (h : IsCyclicAlgebra σ l) (A : CommAlgCat (CommRingCat.of k)) :
    let j := G₀.affinePointsTarget (AffineWeil.unit k L G₀) A
    let θ := (weilGroup k L G₀).affinePointsTarget (AffineWeil.unitGaloisAction k L G₀ σ) A
    Function.Injective j ∧ (∀ z, z ∈ Set.range j ↔ θ z = z) ∧ (∀ z, θ^[l] z = z) := by
  intro j θ
  let : IsClosedImmersion (AffineWeil.unit k L G₀).hom.hom.left :=
    AffineWeil.isClosedImmersion_unit_of_field k L G₀
  let : TopologicalSpace A := ⊤
  let : TopologicalSpace (G₀.affinePoints A) := G₀.affinePointsTopologicalSpace A
  let : TopologicalSpace ((weilGroup k L G₀).affinePoints A) :=
    (weilGroup k L G₀).affinePointsTopologicalSpace A
  refine ⟨(GroupScheme.isEmbedding_affinePointsTarget G₀ (weilGroup k L G₀) A
    (AffineWeil.unit k L G₀)).injective, ?_, ?_⟩
  · intro z
    let : IsGalois k L := h.isGalois_and_zpowers.1
    dsimp only [j, θ]
    rw [AffineWeil.mem_range_unit_iff_galois_fixed]
    refine ⟨fun h' => h' σ, fun h' ρ => ?_⟩
    obtain ⟨m, hm⟩ := (isOfFinOrder_of_finite σ).mem_powers_iff_mem_zpowers.2
      (h.isGalois_and_zpowers.2 ρ)
    rw [← hm, ← unitGalois_iterate]
    clear hm ρ
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, h']
  · intro z
    dsimp only [θ]
    rw [unitGalois_iterate, h.pow_eq_one, unitGaloisAction_one, affinePointsTarget_identity]
    rfl

private theorem twisted {σ : L ≃ₐ[k] L} {l : ℕ} (h : IsCyclicAlgebra σ l)
    (x : (G).affinePoints (A[R])) (y : (H).affinePoints (A[R]))
    (hx : base[R] x = s.diagonalPoints R g)
    (w : TwistedGramWitness (R := R) (K := K) C σ l (upper[R] y)) :
    HasSimilitudeCentralizerComparison (k := k) («H» := H) (R := R) J
      ((H).affinePointsTarget (unitGaloisAut k L G σ).asIso.hom (A[R])) l x y := by
  rw [unitGaloisAut_hom]
  let θ := (H).affinePointsTarget (AffineWeil.unitGaloisAction k L G σ) (A[R])
  let t := coefficientConjugate k L R σ
  let T : U[L ⊗[k] R] →* U[L ⊗[k] R] := s.pointsMap t
  have hE (z : (H).affinePoints (A[R])) : upper[R] (θ z) = T (upper[R] z) :=
    upperGramPoints_twist b s L σ z
  have hJ : upper[R] (J x) = s.diagonalPoints (L ⊗[k] R) g := by
    rw [upperGramPoints_unit, hx, s.pointsMap_diagonalPoints]
  have hn : upper[R] (similitudeOrderedNorm θ l y) = similitudeOrderedNorm T l (upper[R] y) :=
    similitudeOrderedNorm_map (upper[R]).toMonoidHom hE l y
  have hw : w.conjugator⁻¹ * u[L ⊗[k] R] (s.diagonalPoints (L ⊗[k] R) g) * w.conjugator =
      u[L ⊗[k] R] (upper[R] (similitudeOrderedNorm θ l y)) := by
    rw [hn, mul_assoc, inv_mul_eq_iff_eq_mul,
      similitudeOrderedNorm_map _ (T := T) (S := coefficientUnits (B := B) t) (fun _ => rfl)]
    exact w.norm_eq.symm
  have hm : m[L ⊗[k] R] (upper[R] (similitudeOrderedNorm θ l y)) =
      m[L ⊗[k] R] (s.diagonalPoints (L ⊗[k] R) g) := by
    rw [hn, similitudeOrderedNorm_map _ (T := T) (S := Units.map t.toMonoidHom) (fun _ => rfl)]
    exact w.multiplier_eq
  have hfix := weil_fixed (G₀ := G) h (A[R])
  obtain ⟨e, he⟩ := gramEquiv C J θ l hfix.1 hfix.2.1 hfix.2.2 (upper[R]) t hE x y hJ
    w.conjugator hw hm
  refine ⟨e, ?_⟩
  intro S _ _ f r
  exact conjugates C J θ l (upper[R]) x y hJ w.conjugator hw e he (upper[S])
    (tensorMap k L f) r (upperGramPoints_map b s L f)

end FibreCentralizer

open FibreCentralizer

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "eK" => affinePointsEquiv D.basis s (CommAlgCat.of k k)

/-- The algebra conjugators in both fibres induce comparisons compatible with
all further coefficient maps and norm conjugators. -/
theorem similitudeFibreCentralizerComparison : SimilitudeFibreCentralizerComparison D := by
  intro g hg
  obtain ⟨K, P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨C⟩⟩ :=
    similitudeRegularCentralizerFieldsExistence D g hg
  have hk (z : RationalGroupPoints k G) :
      eK z = (s).diagonalPoints k ((s).basePointsEquiv.symm (eK z)) :=
    ((s).basePointsEquiv.apply_symm_apply (eK z)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := exists_adelicGramConjugator_of_stableClass D C hx
    exact ordinary C.centralizer D.basis _ x (affinePointsEquiv_principal D g) w
      (congrArg ((s).baseChange (Adeles k)).underlyingUnit hwx)
      (by rw [← hwx]; rfl)
  · intro x hx
    obtain ⟨w, hw, hwx⟩ := exists_rationalGramConjugator_of_stablyConjugate_atFinitePlace
      D.basis s D.v₁ (hx.2 D.v₁)
    have he := ((s).diagonalPoints_conjugateByWithGram k _ w hw).symm.trans
      ((congrArg ((s).diagonalPoints k) hwx).trans (hk x).symm)
    exact ordinary C.centralizer D.basis g x (hk g) (extendUnit k w)
      (congrArg ((s).baseChange k).underlyingUnit he)
      (by rw [← he]; rfl)
  · intro y hy
    obtain ⟨w⟩ := exists_adelicTwistedGram D C hy
    exact twisted C.centralizer D.basis D.cyclic _ y (affinePointsEquiv_principal D g) w
  · intro y hy
    obtain ⟨w⟩ := exists_rationalTwistedGram D C hy
    exact twisted C.centralizer D.basis D.cyclic g y (hk g) w

end Langlands.BaseChange.Unitary
