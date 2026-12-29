import Langlands.Endoscopy.TransferFactor.ChoicePairing
import Langlands.Endoscopy.Data.CorootRestriction
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity

/-! # The fixed restriction and the two values on the simply connected cover -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Auxiliary

open Data Parameter Cover LocalDuality AlgebraicFundamentalGroup

universe u

section Center

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL)
  {Y : Type u} [AddCommGroup Y] {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}

omit [TopologicalSpace W] in
/-- A central element acts trivially on every nonzero root homomorphism. -/
private theorem central {y : Y} {u : Multiplicative ℂ →* ComplexGL L.n}
    (hu : IsDualRootHom L.group j y u) (hu1 : u ≠ 1)
    (sT : Multiplicative Y →* ℂˣ) (hs : j sT ∈ Data.center L.toMatrixLGroup) :
    sT (ofAdd y) = 1 := by
  by_contra h
  apply hu1
  have key : ∀ c : ℂ, u (ofAdd ((sT (ofAdd y) : ℂ) * c)) = u (ofAdd c) := by
    intro c
    have h1 := hu.2 sT (ofAdd c)
    have hc : j sT * u (ofAdd c) = u (ofAdd c) * j sT :=
      (hs.2 (u (ofAdd c)) (hu.1 (ofAdd c))).symm
    rw [hc, mul_inv_cancel_right, toAdd_ofAdd] at h1
    exact h1.symm
  have ha : (sT (ofAdd y) : ℂ) - 1 ≠ 0 := by
    intro h0
    apply h
    ext
    simpa [sub_eq_zero] using h0
  refine MonoidHom.ext fun d => ?_
  have hc : (sT (ofAdd y) : ℂ) * (toAdd d / ((sT (ofAdd y) : ℂ) - 1)) =
      toAdd d / ((sT (ofAdd y) : ℂ) - 1) + toAdd d := by
    field_simp
    ring
  have h2 := key (toAdd d / ((sT (ofAdd y) : ℂ) - 1))
  rw [hc, ofAdd_add, map_mul, ofAdd_toAdd] at h2
  rw [MonoidHom.one_apply]
  exact mul_eq_left.mp h2

/-- Conjugation by a lift of `w` in the endoscopic group changes `s` by the inverse
of the central cocycle of the datum. -/
private theorem central_quotient {Γ X I : Type u} [Group Γ] [AddCommGroup X] [Fintype I]
    {P : RootPairing I ℤ X Y} {b : P.Base} {ρX : Representation ℤ Γ X}
    {ρY : Representation ℤ Γ Y} {q : W →* Γ} {ψ : X → W → ℂˣ}
    {x : I → Multiplicative ℂ →* ComplexGL L.n} {s c : W → ComplexGL L.n}
    {t : Multiplicative Y →* ℂˣ} (ht : j t = D.s)
    (hc : IsChiEmbedding D.group P b ρX ρY q ψ j x s c) (hm : ∀ w, (c w, w) ∈ D.group) (w : W) :
    j (dualAct q ρY w t * t⁻¹) ∈ Data.center L.toMatrixLGroup := by
  have he : D.s * c w * D.s⁻¹ = D.cocycle w * c w := congrArg Prod.fst (D.conj (c w,w) (hm w))
  have he' : c w * D.s * (c w)⁻¹ * D.s⁻¹ = (D.cocycle w)⁻¹ := by
    have he : D.s * c w * D.s⁻¹ * (c w)⁻¹ = D.cocycle w * c w * (c w)⁻¹ := congrArg (· * (c w)⁻¹) he
    rw [mul_inv_cancel_right] at he
    rw [← he]
    group
  rw [map_mul]
  erw [map_inv j t]
  rw [← IsChiEmbedding.conj_torus q ρY ρX hc, ht, he']
  exact (Data.center L.toMatrixLGroup).inv_mem (D.isCocycle.2.1 w)

end Center

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : Choice F G) [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
  (d : GaloisPinningData F K a.cover)

private local instance {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap F K))
  infer_instance

local notation "R" => rootFinset K a.inclusion
local notation "p" => ADataChange.pull a K
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus
local notation "ρsc" => characterLattice.galoisRepresentation F K a.scTorus
local notation "rY" => cocharacterLattice.galoisRepresentation F K a.torus
local notation "rYsc" => cocharacterLattice.galoisRepresentation F K a.scTorus
local notation "pin" => d.toSplitPinning
local notation "BT" => CommGroupScheme.baseChange (algebraBaseMap F K)

omit [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
private theorem pull_aData (hG : IsConnectedReductive G)
    {A : splitCharacters F K a.torus → Kˣ} {B : splitCharacters F K a.scTorus → Kˣ}
    (ha : IsADatum ρ R A) (hB : ∀ x ∈ R, B (p x) = A x) :
    IsADatum ρsc ((R).image p) B := by
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
  have hR := rootFinset_isGaloisRootSet hG a.isMaximal hsplit
  constructor
  · intro σ β hβ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    have hcomm : ρsc σ (p x) = p (ρ σ x) :=
      characterLattice.galoisRepresentation_precompose F K a.scToTorus σ x
    rw [hcomm, hB _ (hR.galois_mem σ _ hx), hB x hx]
    exact ha.galois σ x hx
  · intro β hβ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    rw [← map_neg p x, hB _ (hR.neg_mem _ hx), hB x hx]
    exact ha.neg x hx

variable {I J : Type u} [Fintype I] [Fintype J] {P : SplitPairing F K a.torus I}
  {PH : SplitPairing F K a.torus J} {b : P.Base} {bH : PH.Base}
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) {q : W →* (K ≃ₐ[F] K)}
  {j : (Multiplicative (a.lattice K) →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {xH : J → Multiplicative ℂ →* ComplexGL L.n}
  {ψ : splitCharacters F K a.torus → W → ℂˣ} {s sH c : W → ComplexGL L.n}
  {t : Multiplicative (a.lattice K) →* ℂˣ}

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType a.cover.X.hom] [Fintype I] in
/-- It suffices that the Weil translates of `t` differ from `t` by characters killing the
coroots. The simply connected cover has cocharacter lattice generated by its coroots. -/
private theorem fixed (hdense : DenseRange q)
    (e : (pin).torus ≅ (BT).obj a.scTorus) (v : I ≃ d.rootIndex)
    (hv : ∀ k, a.corootMap K ((pin).rootDatum.coroot (v k) ≫ e.hom) = P.coroot k)
    (ht : j t = D.s) (hs : IsDualSplitting L.group P b j x s)
    (hc : IsChiEmbedding D.group PH bH ρ rY q ψ j xH sH c) (hm : ∀ w, (c w,w) ∈ D.group) :
    scRestriction F K a t ∈ fixedDual (torusAction F K a.scTorus) := by
  have hsc := isSimplyConnectedFieldExtension F K a.cover
    a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hspan := splitSimplyConnectedCorootSpan K _ hsc _ (pin).isSplitTorus _
    (pin).isMaximalTorus _ _ (pin).isRootDatum (pin).isReduced
  have hw (w : W) (y : a.scLattice K) :
      scRestriction F K a t (ofAdd (torusAction F K a.scTorus (q w)⁻¹ y)) =
        scRestriction F K a t (ofAdd y) := by
    let z := dualAct q rY w t * t⁻¹
    have hz : j z ∈ Data.center L.toMatrixLGroup := central_quotient D ht hc hm w
    change t (ofAdd (a.corootMap K (rYsc (q w)⁻¹ y))) = t (ofAdd (a.corootMap K y))
    rw [← a.corootMap_galois]
    apply mul_inv_eq_one.mp
    change z (ofAdd (a.corootMap K y)) = 1
    obtain ⟨ν,rfl⟩ := (cocharacterLattice.congr e).surjective y
    let scChar := z.comp ((a.corootMap K).toAddMonoidHom.comp
      (cocharacterLattice.congr e).toAddMonoidHom).toMultiplicative
    change scChar (ofAdd ν) = 1
    have hν : ν ∈ Submodule.span ℤ (Set.range (pin).rootDatum.coroot) := by
      change ν ∈ (pin).rootDatum.corootSpan ℤ
      rw [hspan]
      trivial
    induction hν using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      obtain ⟨i, rfl⟩ := v.surjective k
      change z (ofAdd (a.corootMap K ((pin).rootDatum.coroot (v i) ≫ e.hom))) = 1
      rw [hv]
      obtain ⟨u, hu1, hu⟩ := (hs.roots_eq _ (P.ne_zero' i)).mpr ⟨i, rfl⟩
      exact central hu hu1 z hz
    | zero => simp
    | add y y' _ _ h h' => rw [ofAdd_add, map_mul, h, h', one_mul]
    | smul n y _ h => rw [ofAdd_zsmul, map_zpow, h, one_zpow]
  intro σ y
  have hlc := isLocallyConstant_torusAction F K a.scTorus a.scPreimage_isTorus
  obtain ⟨w, hw'⟩ := hdense.mem_nhds (hlc.eventually_eq σ)
  have h := hw w⁻¹ y
  rw [map_inv q, inv_inv, show torusAction F K a.scTorus (q w) = torusAction F K a.scTorus σ
    from hw'] at h
  exact h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [IsAffineHom G.X.hom] [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
/-- The relative invariant at the initial image has a trivial representative. -/
private theorem initial (point : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (κ : fixedDual (torusAction F K a.scTorus)) (hκ : κ.val = scRestriction F K a t) :
    ∃ v, IsDeltaIIIOneValue F K a
      (affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F F) point) point t v := by
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) := ⟨1, fun σ τ => by simp⟩
  have hz : IsLocallyConstant z.val := IsLocallyConstant.one
  refine exists_isDeltaIIIOneValue F K a _ _ _ (lcClass z hz)
    ⟨z, hz, ⟨1, ?_, fun σ => ?_⟩, rfl⟩ κ hκ
  · rw [map_one, inv_one, one_mul, mul_one]
    exact DFunLike.congr_fun (affinePointsTarget_naturality a.torus.toGrp a.inclusion
      (CommAlgCat.ofHom (Algebra.ofId F K))) point
  · change scTorusPoints F K _ 1 = 1 * (σ • 1)⁻¹
    rw [map_one, smul_one, inv_one, mul_one]

/-- Choose one conjugating isomorphism for the cover. Its transported datum identifies
the pullbacks of the ambient roots, and at the same time identifies the coroot map. -/
theorem values [IsAlgClosed K] (hG : IsConnectedReductive G) (hd : IsRationalSplitting d)
    (hdense : DenseRange q) (hP : IsSplitPairingOf a.inclusion P)
    (ht : j t = D.s) (hs : IsDualSplitting L.group P b j x s)
    (hc : IsChiEmbedding D.group PH bH ρ rY q ψ j xH sH c) (hm : ∀ w, (c w,w) ∈ D.group)
    {A : splitCharacters F K a.torus → Kˣ} (ha : IsADatum ρ R A)
    (point : affinePoints a.torus.toGrp (CommAlgCat.of F F)) :
    (∃ v, IsDeltaIValue F K a d A t v) ∧ ∃ v, IsDeltaIIIOneValue F K a
      (affinePointsTarget a.torus.toGrp a.inclusion (CommAlgCat.of F F) point) point t v := by
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hC.smooth
  have hi := a.scInclusion_isMaximalTorus
  obtain ⟨g,e,he⟩ := Splitting.conjugator d hi
  let Q := torusTransportRootDatum e (pin).rootDatum
  have hQ := IsRootDatumOf.torusTransport e _ (ConjugatingIsoRoots.square d a.scInclusion g e he)
    (pin).isRootDatum
  obtain ⟨v,hv⟩ := scRootPullback F K G hG a I d.rootIndex P Q hP hQ
  let κ : fixedDual (torusAction F K a.scTorus) :=
    ⟨scRestriction F K a t, fixed a d D hdense e v (fun k => (hv k).2) ht hs hc hm⟩
  refine ⟨?_, initial a point κ (t := t) rfl⟩
  have hT := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
  have hmem (α) : α ∈ R ↔ ∃ k, P.root k = α := by
    rw [mem_rootFinset (roots_baseChange_finite hG a.inclusion hT),
      ← show Set.range P.root = rootSet K a.inclusion from hP.2.1]
    rfl
  let B := Function.extend Q.root (fun k => A (P.root (v.symm k))) (fun _ => 1)
  have hB (α) (hα : α ∈ R) : B (p α) = A α := by
    obtain ⟨k, rfl⟩ := (hmem α).mp hα
    rw [show p (P.root k) = Q.root (v k) from (hv k).1]
    unfold B
    rw [Function.Injective.extend_apply Q.root.injective, v.symm_apply_apply]
  have hr (k : d.rootIndex) : transportedRoot d e k ∈ (R).image p := by
    obtain ⟨l,rfl⟩ := v.surjective k
    exact Finset.mem_image.mpr ⟨P.root l, (hmem _).mpr ⟨l,rfl⟩, (hv l).1⟩
  obtain ⟨c',hc'⟩ := Splitting.splittingInvariant d hd hi he ((R).image p) hr B
    (pull_aData a hG ha hB)
  exact exists_isDeltaIValue F K a d A t hd ha B hB c' hc' κ rfl

end Langlands.Endoscopy.TransferFactor.Weil.Auxiliary
