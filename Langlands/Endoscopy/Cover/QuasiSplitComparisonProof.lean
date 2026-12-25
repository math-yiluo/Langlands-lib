import Langlands.Endoscopy.Cover.QuasiSplitComparison
import Langlands.Endoscopy.Cover.DeltaIIITwoCocycleTransportProof
import Langlands.Endoscopy.Cover.FiniteWeilMap

/-! # The Langlands–Shelstad data over a separable closure and over a finite splitting field

Proof of `Langlands.Endoscopy.Cover.QuasiSplitCoverComparisonStatement`.

* `TransferFactor.isChiEmbedding_iff_of_eqOn`, `TransferFactor.isDeltaIIITwoCocycle_iff_of_eqOn`:
  the χ-data embeddings of Langlands–Shelstad §2.6 and the cocycle of §3.5 depend on the χ-data
  `χ : X → W → ℂ^×` only through the values `χ α v` with `α` in a set containing the roots and
  their images under `W`, and `v ∈ W_{+α}`;
* `IsPairingTransport.isGaloisRootPairing`, `IsPairingTransport.isRootSubpairing`,
  `IsPairingTransport.isTorusPairing`: the conditions of `IsDeltaIIITwoValue` on the root pairings
  and the pairing with `T(F)` pass from the second data of an `IsPairingTransport` to the first,
  when `W` maps onto the first Galois group;
* `quasiSplitCoverComparison`: the proof of the statement.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u v w x y z

section ChiCongr

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X}

private theorem mem_pairingRootFinset {J : Type y} [Fintype J] {Y : Type x} [AddCommGroup Y]
    (P : RootPairing J ℤ X Y) {α : X} : α ∈ pairingRootFinset P ↔ ∃ i, P.root i = α := by
  simp [pairingRootFinset]

private theorem neg_mem_pairingRootFinset {J : Type y} [Fintype J] {Y : Type x} [AddCommGroup Y]
    (P : RootPairing J ℤ X Y) {α : X} (hα : α ∈ pairingRootFinset P) :
    -α ∈ pairingRootFinset P := by
  obtain ⟨i, rfl⟩ := (mem_pairingRootFinset P).1 hα
  obtain ⟨j, hj⟩ := P.neg_root_mem i
  exact (mem_pairingRootFinset P).2 ⟨j, hj⟩

/-- Weil-form χ-data on `R` (`IsWeilChiDatum`) only depend on the values `χ α v`, `v ∈ W_{+α}`, for
`α` in a set `R'` containing `R`, `-R` and the images of `R` under `W`. -/
theorem IsWeilChiDatum.of_eqOn {R R' : Finset X} {χ χ' : X → W → ℂˣ}
    (hR : ∀ α ∈ R, ∀ w, ρ (q w) α ∈ R') (hneg : ∀ α ∈ R, -α ∈ R')
    (hχ : ∀ α ∈ R', ∀ v ∈ plusStabilizer q ρ α, χ α v = χ' α v)
    (h : IsWeilChiDatum q ρ R χ) : IsWeilChiDatum q ρ R χ' := by
  have hR₁ : ∀ α ∈ R, α ∈ R' := fun α hα => by simpa using hR α hα 1
  refine ⟨fun α hα v hv v' hv' => ?_, fun α hα v hv => ?_, fun α hα w v hv => ?_,
    fun α hα v hv => ?_⟩
  · rw [← hχ α (hR₁ α hα) _ (mul_mem hv hv'), ← hχ α (hR₁ α hα) v hv,
      ← hχ α (hR₁ α hα) v' hv']
    exact h.map_mul α hα v hv v' hv'
  · rw [← hχ (-α) (hneg α hα) v (Cover.neg_mem_plusStabilizer hv), ← hχ α (hR₁ α hα) v hv]
    exact h.neg α hα v hv
  · rw [← hχ _ (hR α hα w) _ (Cover.conj_mem_plusStabilizer hv w), ← hχ α (hR₁ α hα) v hv]
    exact h.galois α hα w v hv
  · rw [← hχ α (hR₁ α hα) _ (Cover.mul_self_mem_plusStabilizer hv)]
    exact h.symmetric α hα v hv

variable {Y : Type x} [AddCommGroup Y] (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- The orbit cochain of LS (2.5) only depends on the values `χ α v`, `v ∈ W_{+α}`, when the
representatives are as in `IsChiChoice`. -/
theorem orbitCochain_eq_of_eqOn {χ χ' : X → W → ℂˣ} {α : X} {S : Finset W} {v₀ v₁ : W}
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W))
    (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    (hχ : ∀ v ∈ plusStabilizer q ρ α, χ α v = χ' α v) (w : W) :
    orbitCochain q ρ pair χ α S v₀ v₁ w = orbitCochain q ρ pair χ' α S v₀ v₁ w := by
  unfold orbitCochain chiSection
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [hχ _ (Cover.cosetCocycle_mem hv (mul_mem (Cover.plusStabilizer_le_pmStabilizer α hv₀)
    (Cover.cosetCocycle_mem hS (Set.mem_univ _))))]

/-- The cochain `r_p` of LS (2.5) only depends on the values `χ α v`, `α ∈ R`, `v ∈ W_{+α}`. -/
theorem chiCochain_eq_of_eqOn (R : Finset X) {χ χ' : X → W → ℂˣ} (p : X → Prop)
    {Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W} (hc : IsChiChoice q ρ R Λ S v₀ v₁)
    (hχ : ∀ α ∈ R, ∀ v ∈ plusStabilizer q ρ α, χ α v = χ' α v) (w : W) :
    chiCochain q ρ pair R χ p Λ S v₀ v₁ w = chiCochain q ρ pair R χ' p Λ S v₀ v₁ w := by
  unfold chiCochain
  congr 1
  refine Finset.prod_congr rfl fun α hα => ?_
  exact orbitCochain_eq_of_eqOn pair (hc.transversal α hα) (hc.v₀_mem α hα)
    (hc.pm_transversal α hα) (hχ α (hc.subset hα)) w

end ChiCongr

section EmbeddingCongr

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ} {n : ℕ}
  (grp : Subgroup (ComplexGL n × W)) {J : Type y} [Fintype J] {X : Type w} [AddCommGroup X]
  {Y : Type x} [AddCommGroup Y] (P : RootPairing J ℤ X Y) (b : P.Base)
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}

theorem isChiEmbedding_of_eqOn {R' : Finset X} {χ χ' : X → W → ℂˣ}
    (hR : ∀ α ∈ pairingRootFinset P, ∀ w, ρX (q w) α ∈ R')
    (hχ : ∀ α ∈ R', ∀ v ∈ plusStabilizer q ρX α, χ α v = χ' α v)
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : J → Multiplicative ℂ →* ComplexGL n}
    {s₀ : W → ComplexGL n} {c : W → ComplexGL n}
    (h : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c) :
    IsChiEmbedding grp P b ρX ρY q χ' j x s₀ c := by
  have hR₁ : ∀ α ∈ pairingRootFinset P, α ∈ R' := fun α hα => by simpa using hR α hα 1
  obtain ⟨hW, Λ, S, v₀, v₁, hC, hw⟩ := h
  refine ⟨hW.of_eqOn hR (fun α hα => hR₁ _ (neg_mem_pairingRootFinset P hα)) hχ, Λ, S, v₀, v₁,
    hC, fun w => ?_⟩
  obtain ⟨ω, m, hT, hcw⟩ := hw w
  refine ⟨ω, m, hT, ?_⟩
  rw [hcw, chiCochain_eq_of_eqOn P.toLinearMap _ _ hC (fun α hα => hχ α (hR₁ α hα)) w]

/-- A χ-data embedding (LS §2.6) for `χ` is one for `χ'` when `χ` and `χ'` agree on `W_{+α}` for
every `α` in a set `R'` containing the images under `W` of the roots. -/
theorem isChiEmbedding_iff_of_eqOn {R' : Finset X} {χ χ' : X → W → ℂˣ}
    (hR : ∀ α ∈ pairingRootFinset P, ∀ w, ρX (q w) α ∈ R')
    (hχ : ∀ α ∈ R', ∀ v ∈ plusStabilizer q ρX α, χ α v = χ' α v)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n) (x : J → Multiplicative ℂ →* ComplexGL n)
    (s₀ : W → ComplexGL n) (c : W → ComplexGL n) :
    IsChiEmbedding grp P b ρX ρY q χ j x s₀ c ↔ IsChiEmbedding grp P b ρX ρY q χ' j x s₀ c :=
  ⟨isChiEmbedding_of_eqOn grp P b hR hχ,
    isChiEmbedding_of_eqOn grp P b hR fun α hα v hv => (hχ α hα v hv).symm⟩

end EmbeddingCongr

section DeltaCongr

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {J : Type v} {JH : Type y} [Fintype J] [Fintype JH]
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing J ℤ X Y) (b : P.Base) (PH : RootPairing JH ℤ X Y) (bH : PH.Base)
  {Γ : Type z} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ}

/-- The cocycle of LS §3.5 for `χ` is one for `χ'` when `χ` and `χ'` agree on `W_{+α}` for every
`α` in a set `R'` containing the images under `W` of the roots of `P` and of `PH`. -/
theorem isDeltaIIITwoCocycle_iff_of_eqOn {R' : Finset X} {χ χ' : X → W → ℂˣ}
    (hR : ∀ α ∈ pairingRootFinset P, ∀ w, ρX (q w) α ∈ R')
    (hRH : ∀ α ∈ pairingRootFinset PH, ∀ w, ρX (q w) α ∈ R')
    (hχ : ∀ α ∈ R', ∀ v ∈ plusStabilizer q ρX α, χ α v = χ' α v)
    (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n) (x : J → Multiplicative ℂ →* ComplexGL L.n)
    (xH : JH → Multiplicative ℂ →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (c : W → Multiplicative Y →* ℂˣ) :
    IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c ↔
      IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ' j x xH s₀ sH c := by
  unfold IsDeltaIIITwoCocycle
  simp only [isChiEmbedding_iff_of_eqOn L.group P b hR hχ,
    isChiEmbedding_iff_of_eqOn D.group PH bH hRH hχ]

end DeltaCongr

end Langlands.Endoscopy.TransferFactor

namespace Langlands.Endoscopy.Cover

open TransferFactor

universe u v v' w w' x y

namespace IsPairingTransport

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {Γ' : Type v'} [Group Γ']
  {q : W →* Γ} {q' : W →* Γ'}
  {J : Type w} {X X' : Type x} [AddCommGroup X] [AddCommGroup X']
  {Y Y' : Type y} [AddCommGroup Y] [AddCommGroup Y']
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y}
  {ρX' : Representation ℤ Γ' X'} {ρY' : Representation ℤ Γ' Y'}
  {P : RootPairing J ℤ X Y} {P' : RootPairing J ℤ X' Y'} {eX : X ≃+ X'} {eY : Y ≃+ Y'}

/-- If `W` maps onto `Γ`, the Galois compatibility of the root pairing passes from the second
data of a transport to the first. -/
theorem isGaloisRootPairing (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY)
    (hq : Function.Surjective q) (h' : IsGaloisRootPairing ρX' ρY' P') :
    IsGaloisRootPairing ρX ρY P := by
  refine ⟨fun σ a b => ?_, fun σ i => ?_⟩
  · obtain ⟨w, rfl⟩ := hq σ
    have e := h'.pairing (q' w) (eX a) (eY b)
    rw [← h.actX, ← h.actY, h.pairing, h.pairing] at e
    exact e
  · obtain ⟨w, rfl⟩ := hq σ
    obtain ⟨i', h1, h2⟩ := h'.root (q' w) i
    refine ⟨i', eX.injective ?_, eY.injective ?_⟩
    · rw [h.actX, ← h.root, h1, h.root]
    · rw [h.actY, ← h.coroot, h2, h.coroot]

/-- The relation `IsRootSubpairing` passes from the second data of two transports along the same
isomorphisms to the first. -/
theorem isRootSubpairing {JH : Type w'} {PH : RootPairing JH ℤ X Y} {PH' : RootPairing JH ℤ X' Y'}
    (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY)
    (hH : IsPairingTransport q q' ρX ρY ρX' ρY' PH PH' eX eY) (hs : IsRootSubpairing P' PH') :
    IsRootSubpairing P PH := by
  refine ⟨LinearMap.ext₂ fun a b => ?_, fun i => ?_⟩
  · rw [← hH.pairing, hs.pairing, h.pairing]
  · obtain ⟨i', h1, h2⟩ := hs.root i
    refine ⟨i', eX.injective ?_, eY.injective ?_⟩
    · rw [← hH.root, ← h.root, h1]
    · rw [← hH.coroot, ← h.coroot, h2]

/-- `dualTransport eY` carries the 1-cocycles of `W` in `T̂` for `q` to those for `q'`. -/
theorem isDualCocycle_dualTransport (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY)
    {c : W → Multiplicative Y →* ℂˣ} (hc : IsDualCocycle q ρY c) :
    IsDualCocycle q' ρY' fun w => dualTransport eY (c w) := by
  intro w w'
  have e := congrArg (dualTransport eY) (hc w w')
  rw [map_mul] at e
  show dualTransport eY (c (w * w')) =
    dualTransport eY (c w) * TransferFactor.dualAct q' ρY' w (dualTransport eY (c w'))
  rw [e]
  congr 1
  exact h.dualTransport_galois w (c w')

/-- A pairing with `T(F)` of the shape `IsTorusPairing` for the second data, composed with
`dualTransport eY`, is one for the first data. -/
theorem isTorusPairing (h : IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY) {T : Type*}
    [CommGroup T] {pair : (W → Multiplicative Y' →* ℂˣ) → T →* ℂˣ}
    (hp : IsTorusPairing q' ρY' pair) :
    IsTorusPairing q ρY fun c => pair fun w => dualTransport eY (c w) := by
  refine ⟨fun c c' hc hc' => ?_, fun t => ?_⟩
  · have e : (fun w => dualTransport eY ((c * c') w)) =
        (fun w => dualTransport eY (c w)) * fun w => dualTransport eY (c' w) :=
      funext fun w => map_mul (dualTransport eY) (c w) (c' w)
    rw [e]
    exact hp.map_mul _ _ (h.isDualCocycle_dualTransport hc) (h.isDualCocycle_dualTransport hc')
  · have e : (fun w => dualTransport eY (TransferFactor.dualAct q ρY w t * t⁻¹)) =
        fun w => TransferFactor.dualAct q' ρY' w (dualTransport eY t) *
          (dualTransport eY t)⁻¹ := by
      funext w
      rw [map_mul]
      refine congrArg₂ (· * ·) (h.dualTransport_galois w t) ?_
      exact map_inv (dualTransport eY) t
    rw [e]
    exact hp.coboundary _

end IsPairingTransport

/-- **Proof of `QuasiSplitCoverComparisonStatement`.** Write `χ_K'(α) = χ_E(eX⁻¹ α)` for the
χ-data over `E` carried to the lattices of `T_K`. The transport statements
`chiEmbeddingTransport` and `deltaIIITwoCocycleTransport` identify the χ-data embeddings and
the cocycles of `Δ_III₂` over `E` (for `χ_E`) with those over `K` for `χ_K'`. On the stabilizer
`W_{+α}` of a root `α` of `G`, `χ_K'(α) = c.weilChi(α)`: the stabilizers for `q` and for
`finiteWeilMap q` agree, `art_E` maps to `art` (`IsArtinRestriction`) and `chi_weilChi` holds. The
roots of `c.rootDatum` and `c.rootDatumH` and their Galois images are roots of `G` (the Galois
compatibility comes from the field `deltaIIITwo` of `IsQuasiSplitChoice`), so the χ-data
embeddings and the cocycles are the same for `χ_K'` and for `c.weilChi`
(`isChiEmbedding_iff_of_eqOn`, `isDeltaIIITwoCocycle_iff_of_eqOn`). For the values of `Δ_III₂`,
the conditions on the root pairings and on the pairing with `T(F)` hold over `K` by
`IsQuasiSplitChoice.deltaIIITwo`, and pass to `E` by transport, `finiteWeilMap q` being onto
`Gal(E/F)` since `q` has dense range (`finiteWeilMap_surjective`); the cocycles correspond under
`dualTransport eY`, which is bijective. -/
theorem quasiSplitCoverComparison : QuasiSplitCoverComparisonStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH γH γG c
    hc hdense E _ _ _ _ qE hqE artE hart eX eY P b PH bH heX hP hPH hb hbH
  dsimp only
  rw [hqE]
  -- The facts over `K` contained in the admissible choice.
  obtain ⟨_, hgalG, hgalH, -, htorus, -⟩ := hc.deltaIIITwo
  have hsub := hc.rootSubpairing
  obtain ⟨-, hrange, -⟩ := hc.rootDatum
  have hfin : (rootSet K c.inclusion).Finite := by
    have := Set.finite_range c.rootDatum.root
    rw [hrange] at this
    exact this
  have hrootK : ∀ i, c.rootDatum.root i ∈ rootFinset K c.inclusion := by
    intro i
    have : c.rootDatum.root i ∈ Set.range c.rootDatum.root := Set.mem_range_self i
    rw [hrange] at this
    exact (mem_rootFinset hfin).2 this
  have hRG : ∀ α ∈ pairingRootFinset c.rootDatum, ∀ w,
      characterLattice.galoisRepresentation F K c.torus (q w) α ∈ rootFinset K c.inclusion := by
    intro α hα w
    obtain ⟨i, rfl⟩ := (mem_pairingRootFinset _).1 hα
    obtain ⟨i', h1, -⟩ := hgalG.root (q w) i
    rw [h1]
    exact hrootK i'
  have hRH : ∀ α ∈ pairingRootFinset c.rootDatumH, ∀ w,
      characterLattice.galoisRepresentation F K c.torus (q w) α ∈ rootFinset K c.inclusion := by
    intro α hα w
    obtain ⟨i, rfl⟩ := (mem_pairingRootFinset _).1 hα
    obtain ⟨i', h1, -⟩ := hgalH.root (q w) i
    obtain ⟨i'', h2, -⟩ := hsub.root i'
    rw [h1, h2]
    exact hrootK i''
  -- The χ-data over `E`, carried to the lattices of `T_K`, agree with `c.weilChi` at the roots.
  let χK : splitCharacters F K c.torus → W → ℂˣ := fun α w =>
    weilChi qE artE (chiRestriction F E K c.torus c.chi) (eX.symm α) w
  have hagree : ∀ α ∈ rootFinset K c.inclusion,
      ∀ v ∈ plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α,
        χK α v = c.weilChi α v := by
    intro α hα v hv
    have hstab : plusStabilizer qE.toMonoidHom (characterLattice.galoisRepresentation F E c.torus)
        (eX.symm α) = plusStabilizer q (characterLattice.galoisRepresentation F K c.torus) α := by
      rw [hqE, ← hP.plusStabilizer_eq, AddEquiv.apply_symm_apply]
    have hext : characterExtension F E K c.torus (eX.symm α) = α := by
      rw [← heX, AddEquiv.apply_symm_apply]
    change c.chi (characterExtension F E K c.torus (eX.symm α))
        (Units.map (algebraMap E K : E →* K)
          (artE (plusStabilizer qE.toMonoidHom (characterLattice.galoisRepresentation F E c.torus)
            (eX.symm α)) v)) = c.weilChi α v
    rw [hstab, hext, hc.chi_weilChi α hα v hv]
    congr 1
    exact Units.ext (hart α hα v hv)
  have hχT : ∀ α, ∀ w ∈ plusStabilizer (finiteWeilMap F E K q)
      (characterLattice.galoisRepresentation F E c.torus) α,
      χK (eX α) w = weilChi qE artE (chiRestriction F E K c.torus c.chi) α w := by
    intro α w _
    change weilChi qE artE (chiRestriction F E K c.torus c.chi) (eX.symm (eX α)) w = _
    rw [AddEquiv.symm_apply_apply]
  -- The transports along `eX`, `eY`.
  have tG := (chiEmbeddingTransport W (E ≃ₐ[F] E) (K ≃ₐ[F] K) (finiteWeilMap F E K q) q _ _ _ _
    _ _ _ _ _ P c.rootDatum eX eY hP b c.base hb.symm L.n L.group _ χK hχT
    (c.dualTorus.comp (dualTransport eY)) c.dualTorus (fun _ => rfl) c.rootHom s₀).2
  have tH := (chiEmbeddingTransport W (E ≃ₐ[F] E) (K ≃ₐ[F] K) (finiteWeilMap F E K q) q _ _ _ _
    _ _ _ _ _ PH c.rootDatumH eX eY hPH bH c.baseH hbH.symm L.n D.group _ χK hχT
    (c.dualTorus.comp (dualTransport eY)) c.dualTorus (fun _ => rfl) c.rootHomH sH).2
  have tD := fun a => deltaIIITwoCocycleTransport W L aL D (E ≃ₐ[F] E) (K ≃ₐ[F] K)
    (finiteWeilMap F E K q) q _ _ _ _ _ _ _ _ _ _ P c.rootDatum PH c.rootDatumH eX eY hP hPH
    b c.base bH c.baseH hb.symm hbH.symm _ χK hχT (c.dualTorus.comp (dualTransport eY))
    c.dualTorus (fun _ => rfl) c.rootHom c.rootHomH s₀ sH a
  have hcoc : ∀ a : W → SplitDual F E c.torus,
      IsDeltaIIITwoCocycle D P b PH bH (characterLattice.galoisRepresentation F E c.torus)
          (torusAction F E c.torus) (finiteWeilMap F E K q)
          (weilChi qE artE (chiRestriction F E K c.torus c.chi))
          (c.dualTorus.comp (dualTransport eY)) c.rootHom c.rootHomH s₀ sH a ↔
        IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi
          c.dualTorus c.rootHom c.rootHomH s₀ sH fun w => dualTransport eY (a w) := fun a =>
    (tD a).1.trans (isDeltaIIITwoCocycle_iff_of_eqOn D _ _ _ _ hRG hRH hagree _ _ _ _ _ _)
  have hsurj : Function.Surjective (finiteWeilMap F E K q) := finiteWeilMap_surjective F E K hdense
  refine ⟨fun cG => ?_, fun cH => ?_, hcoc, fun v => ?_⟩
  · exact (isChiEmbedding_iff_of_eqOn _ _ _ hRG hagree _ _ _ _).symm.trans (tG cG).symm
  · exact (isChiEmbedding_iff_of_eqOn _ _ _ hRH hagree _ _ _ _).symm.trans (tH cH).symm
  · have hgalGE := hP.isGaloisRootPairing hsurj hgalG
    have hgalHE := hPH.isGaloisRootPairing hsurj hgalH
    have hsubE := hP.isRootSubpairing hPH hsub
    have htorusE := hP.isTorusPairing htorus
    unfold IsDeltaIIITwoValue
    constructor
    · rintro ⟨-, -, -, -, a, ha, rfl⟩
      refine ⟨hgalGE, hgalHE, hsubE, htorusE, fun w => dualTransport eY.symm (a w), ?_, ?_⟩
      · rw [hcoc]
        simpa only [dualTransport_dualTransport_symm] using ha
      · simp only [dualTransport_dualTransport_symm]
    · rintro ⟨-, -, -, -, a, ha, rfl⟩
      exact ⟨hgalG, hgalH, hsub, htorus, _, (hcoc a).1 ha, rfl⟩

end Langlands.Endoscopy.Cover
