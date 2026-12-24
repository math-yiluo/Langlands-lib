import Langlands.Endoscopy.Cover.FiniteDescent
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter
import Langlands.GroupScheme.Reductive.RootDatumBaseChangeProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumCorootComparison
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.SplitExistence.RootDatumOf
import Mathlib.FieldTheory.Galois.Infinite

/-! # Descent to a finite Galois splitting field

Compare the two stabilizer fields and their norm relation, then identify the two
root data using scalar extension and uniqueness of the actual coroots.
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme TransferFactor

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace FiniteSplitting

section Fields

variable {F E K : Type u} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K] [IsGalois F E] [IsGalois F K]
  {X Y : Type v} [AddCommGroup X] [AddCommGroup Y]
  {ρ : Representation ℤ (E ≃ₐ[F] E) X} {ρ' : Representation ℤ (K ≃ₐ[F] K) Y}
  {e : X ≃+ Y} (h : ∀ (σ : K ≃ₐ[F] K) α, e (ρ (σ.restrictNormal E) α) = ρ' σ (e α))

local notation "ιᵤ" => Units.map (algebraMap E K : E →* K)

omit [IsGalois F K] in
private theorem units_conj (σ : K ≃ₐ[F] K) (x : Eˣ) :
    ιᵤ (Units.map (σ.restrictNormal E : E →* E) x) = Units.map (σ : K →* K) (ιᵤ x) :=
  Units.ext (σ.restrictNormal_commutes E (x : E))

/-- Identify the fixed-unit condition for any two matching predicates on automorphisms. -/
private theorem fixed_iff (x : Eˣ) (p : (E ≃ₐ[F] E) → Prop) (p' : (K ≃ₐ[F] K) → Prop)
    (hp : ∀ σ : K ≃ₐ[F] K, p (σ.restrictNormal E) ↔ p' σ) :
    (∀ σ : E ≃ₐ[F] E, p σ → σ (x : E) = x) ↔
      (∀ σ : K ≃ₐ[F] K, p' σ → σ (ιᵤ x : K) = ιᵤ x) := by
  constructor
  · intro hx σ hσ
    exact (σ.restrictNormal_commutes E x).symm.trans
      (congrArg (algebraMap E K) (hx _ ((hp σ).mpr hσ)))
  · intro hx τ
    obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[F] K, σ.restrictNormal E = τ :=
      AlgEquiv.restrictNormalHom_surjective K τ
    intro hσ
    apply (algebraMap E K).injective
    exact (σ.restrictNormal_commutes E x).trans (hx σ ((hp σ).mp hσ))

include h

private theorem units_iff (α : X) (x : Eˣ) :
    x ∈ rootFieldUnits ρ α ↔ ιᵤ x ∈ rootFieldUnits ρ' (e α) := by
  apply fixed_iff x (fun τ => ρ τ α = α) (fun σ => ρ' σ (e α) = e α)
  intro σ
  rw [← h, e.injective.eq_iff]

private theorem pmUnits_iff (α : X) (x : Eˣ) :
    x ∈ pmRootFieldUnits ρ α ↔ ιᵤ x ∈ pmRootFieldUnits ρ' (e α) := by
  apply fixed_iff x (fun τ => ρ τ α = α ∨ ρ τ α = -α)
    (fun σ => ρ' σ (e α) = e α ∨ ρ' σ (e α) = -e α)
  intro σ
  rw [← h, ← map_neg, e.injective.eq_iff, e.injective.eq_iff]

/-- The stabilizer of each extended character contains `Gal(K/E)`. -/
private theorem lift_unit (α : X) {x : Kˣ} (hx : x ∈ rootFieldUnits ρ' (e α)) :
    ∃ y ∈ rootFieldUnits ρ α, ιᵤ y = x := by
  have : IsGalois E K := IsGalois.tower_top_of_isGalois F E K
  have hfix : (x : K) ∈ Set.range (algebraMap E K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    have hr : (τ.restrictScalars F).restrictNormal E = 1 := by
      ext z
      apply (algebraMap E K).injective
      exact ((τ.restrictScalars F).restrictNormal_commutes E z).trans (τ.commutes z)
    apply hx (τ.restrictScalars F)
    rw [← h, hr, map_one, Module.End.one_apply]
  obtain ⟨y, hy⟩ := hfix
  have h0 : y ≠ 0 := fun hy0 => x.ne_zero (hy.symm.trans (hy0 ▸ map_zero (algebraMap E K)))
  have he : ιᵤ (Units.mk0 y h0) = x := Units.ext hy
  exact ⟨_, (units_iff h α _).mpr (he.symm ▸ hx), he⟩

private theorem symmetric_iff (α : X) : IsSymmetric ρ α ↔ IsSymmetric ρ' (e α) := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[F] K, σ.restrictNormal E = τ :=
      AlgEquiv.restrictNormalHom_surjective K τ
    exact ⟨σ, by rw [← h, hτ, map_neg]⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.restrictNormal E, e.injective (by rw [h, hσ, map_neg])⟩

/-- The quadratic norm condition uses exactly the same elements and conjugates. -/
private theorem norm_iff (α : X) (x : Eˣ) :
    IsRootNorm ρ α x ↔ IsRootNorm ρ' (e α) (ιᵤ x) := by
  constructor
  · rintro ⟨y, hy, τ, hτ, hx⟩
    obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[F] K, σ.restrictNormal E = τ :=
      AlgEquiv.restrictNormalHom_surjective K τ
    refine ⟨ιᵤ y, (units_iff h α y).mp hy, σ, by rw [← h, hτ, map_neg], ?_⟩
    change algebraMap E K (x : E) = algebraMap E K (y : E) * σ (algebraMap E K (y : E))
    rw [hx, map_mul, AlgEquiv.restrictNormal_commutes]
  · rintro ⟨z, hz, σ, hσ, hx⟩
    obtain ⟨y, hy, rfl⟩ := lift_unit h α hz
    refine ⟨y, hy, σ.restrictNormal E, e.injective (by rw [h, hσ, map_neg]), ?_⟩
    apply (algebraMap E K).injective
    rw [map_mul, AlgEquiv.restrictNormal_commutes]
    exact hx

variable {R : Finset X} {R' : Finset Y} (hR : ∀ α, α ∈ R ↔ e α ∈ R')

include hR

/-- Restriction to `Eˣ` at the corresponding characters detects all four χ-data axioms. -/
theorem chi_iff (χ : Y → Kˣ → ℂˣ) :
    IsChiDatum ρ R (fun α x => χ (e α) (ιᵤ x)) ↔ IsChiDatum ρ' R' χ := by
  classical
  constructor
  · intro hχ
    constructor
    · intro β hβ z hz t ht
      obtain ⟨α, rfl⟩ := e.surjective β
      obtain ⟨x, hx, rfl⟩ := lift_unit h α hz
      obtain ⟨y, hy, rfl⟩ := lift_unit h α ht
      simpa only [map_mul] using hχ.map_mul α ((hR α).mpr hβ) x hx y hy
    · intro σ β hβ z hz
      obtain ⟨α, rfl⟩ := e.surjective β
      obtain ⟨x, hx, rfl⟩ := lift_unit h α hz
      rw [← h, ← units_conj]
      exact hχ.galois (σ.restrictNormal E) α ((hR α).mpr hβ) x hx
    · intro β hβ z hz
      obtain ⟨α, rfl⟩ := e.surjective β
      obtain ⟨x, hx, rfl⟩ := lift_unit h α hz
      rw [← map_neg]
      exact hχ.neg α ((hR α).mpr hβ) x hx
    · intro β hβ hs z hz
      obtain ⟨α, rfl⟩ := e.surjective β
      obtain ⟨x, _, rfl⟩ := lift_unit h α (x := z) (fun σ hσ => hz σ (.inl hσ))
      simpa only [norm_iff h] using hχ.quadratic α ((hR α).mpr hβ)
        ((symmetric_iff h α).mpr hs) x ((pmUnits_iff h α x).mpr hz)
  · intro hχ
    constructor
    · intro α hα x hx y hy
      rw [map_mul]
      exact hχ.map_mul _ ((hR α).mp hα) _ ((units_iff h α x).mp hx) _ ((units_iff h α y).mp hy)
    · intro τ α hα x hx
      obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[F] K, σ.restrictNormal E = τ :=
        AlgEquiv.restrictNormalHom_surjective K τ
      rw [h, units_conj]
      exact hχ.galois σ _ ((hR α).mp hα) _ ((units_iff h α x).mp hx)
    · intro α hα x hx
      rw [map_neg]
      exact hχ.neg _ ((hR α).mp hα) _ ((units_iff h α x).mp hx)
    · intro α hα hs x hx
      simpa only [norm_iff h] using hχ.quadratic _ ((hR α).mp hα)
        ((symmetric_iff h α).mp hs) _ ((pmUnits_iff h α x).mp hx)

/-- An equivariant family takes its values at roots in the corresponding fixed fields.
Stability of the roots makes it enough to prescribe those values alone. -/
theorem descend_a (hstable : IsGaloisRootSet ρ R) {a : Y → Kˣ} (ha : IsADatum ρ' R' a) :
    ∃ b : X → Eˣ, IsADatum ρ R b ∧ ∀ α ∈ R, algebraMap E K (b α : E) = (a (e α) : K) := by
  have hv : ∀ α : X, ∃ y : Eˣ, α ∈ R → algebraMap E K (y : E) = (a (e α) : K) := by
    intro α
    by_cases hα : α ∈ R
    · have hfix : a (e α) ∈ rootFieldUnits ρ' (e α) := by
        intro σ hσ
        rw [← ha.galois σ _ ((hR α).mp hα), hσ]
      obtain ⟨y, _, hy⟩ := lift_unit h α hfix
      exact ⟨y, fun _ => congrArg Units.val hy⟩
    · exact ⟨1, fun hmem => (hα hmem).elim⟩
  choose b hb using hv
  refine ⟨b, ⟨?_, ?_⟩, hb⟩
  · intro τ α hα
    obtain ⟨σ, rfl⟩ : ∃ σ : K ≃ₐ[F] K, σ.restrictNormal E = τ :=
      AlgEquiv.restrictNormalHom_surjective K τ
    apply (algebraMap E K).injective
    rw [hb _ (hstable.galois_mem _ _ hα), AlgEquiv.restrictNormal_commutes,
      hb _ hα, h, ha.galois σ _ ((hR α).mp hα)]
  · intro α hα
    apply (algebraMap E K).injective
    rw [hb _ (hstable.neg_mem _ hα), e.map_neg, map_neg, hb _ hα, ha.neg _ ((hR α).mp hα)]

end Fields

section Pairings

variable {I X X' Y Y' : Type*} [AddCommGroup X] [AddCommGroup X']
  [AddCommGroup Y] [AddCommGroup Y'] (P : RootDatum I X Y)
  (f : X ≃ₗ[ℤ] X') (g : Y ≃ₗ[ℤ] Y')

/-- Relabeling both lattices leaves reducedness unchanged. -/
theorem reduced_iff : (P.map (Equiv.refl I) f g).IsReduced ↔ P.IsReduced := by
  rw [RootPairing.isReduced_iff, RootPairing.isReduced_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have he : ![f (P.root i), f (P.root j)] = f.toLinearMap ∘ ![P.root i, P.root j] := by
    funext k
    fin_cases k <;> rfl
  change (¬ LinearIndependent ℤ ![f (P.root i), f (P.root j)] →
    f (P.root i) = f (P.root j) ∨ f (P.root i) = -f (P.root j)) ↔ _
  rw [he, f.toLinearMap.linearIndependent_iff f.ker, ← map_neg, f.injective.eq_iff,
    f.injective.eq_iff]

/-- Transport the base without changing any simple index. -/
theorem base_exists (b : P.Base) :
    ∃ b' : (P.map (Equiv.refl I) f g).Base, b'.support = b.support := by
  classical
  let d := SplitExistence.rootPairingMapEquiv P f g
  refine ⟨b.map d, ?_⟩
  rw [RootPairing.Base.support_map_eq]
  change b.support.image id = b.support
  exact Finset.image_id

end Pairings

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Actual

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} {I J : Type*}
  {P : RootDatum I (characterLattice T) (cocharacterLattice T)}
  {Q : RootDatum J (characterLattice T) (cocharacterLattice T)}

/-- Reuse the actual normalizing points of `Q` at the corresponding indices of `P`. -/
private theorem of_reindex (hQ : IsRootDatumOf i Q) (d : I ≃ J)
    (hp : P.toLinearMap = latticePairing T)
    (hr : ∀ j, P.root j = Q.root (d j)) (hc : ∀ j, P.coroot j = Q.coroot (d j)) :
    IsRootDatumOf i P := by
  refine ⟨hp, ?_, fun j => ?_⟩
  · rw [← hQ.2.1]
    ext χ
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨d j, (hr j).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨d.symm j, by rw [hr, d.apply_symm_apply]⟩
  · obtain ⟨n, σ, hn, hσ⟩ := hQ.2.2 (d j)
    refine ⟨n, σ, hn, hσ.trans ?_⟩
    apply LinearEquiv.ext
    intro χ
    simp only [RootPairing.reflection_apply, RootPairing.coroot', LinearMap.flip_apply,
      hp, hQ.1, hr, hc]

/-- Compare any two actual root data, allowing index types in different universes. -/
private theorem match_indices [LocallyOfFiniteType G.X.hom] (hT : IsSplitTorus T.toGrp)
    (hi : IsMaximalTorus i) (hP : IsRootDatumOf i P) (hQ : IsRootDatumOf i Q) :
    ∃ d : I ≃ J, (∀ j, Q.root (d j) = P.root j) ∧ ∀ j, Q.coroot (d j) = P.coroot j := by
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  have : Finite (weylImage i) := splitTorusWeylImageFinite k G T hT i hi.2.1
  exact ⟨hP.rootIndexEquiv i hQ, hP.rootIndexEquiv_root i hQ, hP.rootIndexEquiv_coroot i hQ⟩

end Actual

section Tower

variable {F E K : Type u} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : T.toGrp ⟶ G}

local notation "TE" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F E)) T
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T
local notation "GE" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) G
local notation "GK" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "iE" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap F E)) i
local notation "iK" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap F K)) i

variable (K) in
/-- Extension of a character followed by identification with the direct base change. -/
def extendX (hT : IsSplitTorus (TE).toGrp) : splitCharacters F E T ≃+ splitCharacters F K T :=
  (characterLattice.baseChangeEquiv (algebraBaseMap E K) _ hT).trans
    (characterLattice.congr (torusTowerIso F E K T).symm)

variable (K) in
/-- The analogous extension on cocharacters. -/
def extendY (hT : IsSplitTorus (TE).toGrp) : cocharacterLattice TE ≃+ cocharacterLattice TK :=
  AddEquiv.ofBijective (cocharacterLattice.towerExtension F E K T)
    (cocharacterLattice.towerExtension_bijective F E K T hT)

theorem extendX_galois [Normal F E] (hT : IsSplitTorus (TE).toGrp) (σ : K ≃ₐ[F] K)
    (α : splitCharacters F E T) :
    extendX K hT (characterLattice.galoisRepresentation F E T (σ.restrictNormal E) α) =
      characterLattice.galoisRepresentation F K T σ (extendX K hT α) :=
  characterLattice.towerExtension_restrictNormal σ α

theorem extendY_galois [Normal F E] (hT : IsSplitTorus (TE).toGrp) (σ : K ≃ₐ[F] K)
    (ν : cocharacterLattice TE) :
    extendY K hT (cocharacterLattice.galoisRepresentation F E T (σ.restrictNormal E) ν) =
      cocharacterLattice.galoisRepresentation F K T σ (extendY K hT ν) :=
  cocharacterLattice.towerExtension_galois F E K T hT (σ.restrictNormal E) σ
    (fun x => (σ.restrictNormal_commutes E x).symm) ν

local instance affine_pullback {k L : Type u} [Field k] [Field L] [Algebra k L]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k L)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap k L))
  infer_instance

/-- Construct a single pair of actual root data with matching roots and coroots, by
extending an actual datum of the split maximal torus over `E`. -/
private theorem reference_data (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus (TE).toGrp) :
    ∃ (J : Type u) (QE : SplitPairing F E T J) (QK : SplitPairing F K T J),
      IsSplitPairingOf i QE ∧ IsSplitPairingOf i QK ∧
      (∀ j, QK.root j = extendX K hT (QE.root j)) ∧
      (∀ j, QK.coroot j = extendY K hT (QE.coroot j)) := by
  have hGE := hG.baseChange_fieldPoint (algebraBaseMap F E)
  have : Smooth G.X.hom := hG.smooth
  have : Smooth (GE).X.hom := hGE.smooth
  have hiE := (maximalTorusBaseChange F E G T i hi.1 hi.2.1).mp hi
  obtain ⟨J, _, QE, hQE, _⟩ := rootDatumExistence E GE hGE TE hT iE hiE
  let QK := torusTransportRootDatum (torusTowerIso F E K T).symm
    (SplitRootDatum.baseChange (algebraBaseMap E K) TE hT QE)
  refine ⟨J, QE, QK, hQE, ?_, fun _ => rfl, fun _ => rfl⟩
  have hQ := hQE.baseChange (K := K) GE TE hT iE
  have hs : (GroupScheme.baseChange (algebraBaseMap E K)).map iE ≫ (groupTowerIso F E K G).inv =
      CommGroupScheme.groupHom (torusTowerIso F E K T).inv ≫ iK := by
    rw [baseChange_map_eq_groupTowerIso, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  exact hQ.torusTransport (torusTowerIso F E K T).symm (groupTowerIso F E K G).symm hs

omit [LocallyOfFiniteType G.X.hom] in
/-- Descend an arbitrary actual pairing on the same indices, comparing coroots
with the reference datum over `K` before applying the inverse lattice maps. -/
private theorem descend_actual (hT : IsSplitTorus (TE).toGrp) (hTK : IsSplitTorus (TK).toGrp)
    (hiK : IsMaximalTorus (T := TK) iK) [LocallyOfFiniteType (GK).X.hom]
    {J : Type u} {QE : SplitPairing F E T J} {QK : SplitPairing F K T J}
    (hQE : IsSplitPairingOf i QE) (hQK : IsSplitPairingOf i QK)
    (hr : ∀ j, QK.root j = extendX K hT (QE.root j))
    (hc : ∀ j, QK.coroot j = extendY K hT (QE.coroot j))
    {I : Type v} {PK : SplitPairing F K T I} (hP : IsSplitPairingOf i PK) :
    IsSplitPairingOf i (PK.map (Equiv.refl I) (extendX K hT).symm.toIntLinearEquiv
      (extendY K hT).symm.toIntLinearEquiv) := by
  obtain ⟨d, hdr, hdc⟩ := match_indices hTK hiK hP hQK
  apply of_reindex hQE d
  · apply LinearMap.ext
    intro α
    apply LinearMap.ext
    intro ν
    change PK.toLinearMap (extendX K hT α) (extendY K hT ν) = _
    rw [hP.1]
    exact cocharacterLattice.pairing_towerExtension F E K T α ν
  · intro j
    change (extendX K hT).symm (PK.root j) = _
    rw [← hdr, hr, AddEquiv.symm_apply_apply]
  · intro j
    change (extendY K hT).symm (PK.coroot j) = _
    rw [← hdc, hc, AddEquiv.symm_apply_apply]

end Tower

end FiniteSplitting

open FiniteSplitting

/-- Over a Galois overfield of a finite Galois splitting field the lattices and
actual root data are obtained by extension, and χ-data and a-data descend. -/
theorem finiteSplittingDescent : FiniteSplittingDescentStatement.{u, v, w} := by
  intro F E K _ _ _ _ _ _ _ _ _ _ T hT
  have hx := extendX_galois (K := K) hT
  have hy := extendY_galois (K := K) hT
  refine ⟨extendX K hT, extendY K hT, rfl, rfl,
    cocharacterLattice.pairing_towerExtension F E K T, hx, hy, ?_⟩
  intro G _ _ i hG hi
  have : Smooth G.X.hom := hG.smooth
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom :=
    (hG.baseChange_fieldPoint (algebraBaseMap F K)).smooth
  have hiK := (maximalTorusBaseChange F K G T i hi.1 hi.2.1).mp hi
  have hTK : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp :=
    IsSplitTorus.of_iso (groupTowerIso F E K T.toGrp) (hT.baseChange (algebraBaseMap E K))
  obtain ⟨J, QE, QK, hQE, hQK, hr, hc⟩ := reference_data (K := K) hG hi hT
  have hR (α : splitCharacters F E T) :
      α ∈ rootFinset E i ↔ extendX K hT α ∈ rootFinset K i := by
    rw [mem_rootFinset (roots_baseChange_finite hG i hT),
      mem_rootFinset (roots_baseChange_finite hG i hTK)]
    have rE : Set.range QE.root = rootSet E i := hQE.2.1
    have rK : Set.range QK.root = rootSet K i := hQK.2.1
    rw [← rE, ← rK]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, hr j⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (extendX K hT).injective ((hr j).symm.trans hj)⟩
  refine ⟨hR, ?_, chi_iff hx hR, fun _ ha =>
    descend_a hx hR (rootFinset_isGaloisRootSet hG hi hT) ha⟩
  intro I PK hP
  let f : splitCharacters F K T ≃ₗ[ℤ] splitCharacters F E T := (extendX K hT).symm.toIntLinearEquiv
  let g : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) ≃ₗ[ℤ]
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T) :=
    (extendY K hT).symm.toIntLinearEquiv
  refine ⟨PK.map (Equiv.refl I) f g, descend_actual hT hTK hiK hQE hQK hr hc hP,
    ?_, reduced_iff PK f g, base_exists PK f g⟩
  intro W _ q
  exact ⟨fun w => hx (q w), fun w => hy (q w), fun _ _ => rfl,
    fun j => ((extendX K hT).apply_symm_apply (PK.root j)).symm,
    fun j => ((extendY K hT).apply_symm_apply (PK.coroot j)).symm⟩

end Langlands.Endoscopy.Cover
