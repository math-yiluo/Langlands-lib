import Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.Endoscopy.LocalDuality.TorusCupDescent
import Langlands.Endoscopy.LocalDuality.TorusDualityProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots

/-! # Proof of the transport of `Δ_I Δ_III₁` along a transport of admissible choices

`Weil.deltaIDeltaIIIOneTransport` proves `Weil.DeltaIDeltaIIIOneTransportStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilTransportConditionalStatements`), following
Langlands–Shelstad, *On the definition of transfer factors*, Lemmas 3.2.B and 3.4.A. The core
result is `deltaIDeltaIIIOne_transport`: if `φ : T ≅ T'` and `φ_sc : T_sc ≅ T'_sc` are on
`K`-points the conjugation by `h' h⁻¹`, where `h`, `h'` conjugate `γ_G` to `γ_T`, `γ_{T'}`, then
the splitting invariant `λ(T'_sc)` for the transported `a`-data is
`φ_sc(λ(T_sc)) · φ_sc(inv)⁻¹ · inv'`, and pairing with the transported `s_T` gives
`Δ_I' Δ_III₁' = Δ_I Δ_III₁`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section PointExt

/-- Over a separably closed field, morphisms from a smooth scheme to a separated one are
determined by their values at rational points. -/
theorem hom_ext_of_rationalPoints_sepClosed {K : Type u} [Field K] [IsSepClosed K]
    {X Y : Over (Spec (CommRingCat.of K))} [Smooth X.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ X, p ≫ f = p ≫ g) : f = g := by
  have : IsReduced X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ X.hom
  exact Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed K X)
    h

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Two homomorphisms between base changes to a separably closed `K` of group schemes over `F`
agree when they agree on `K`-points (through `basePoints`). -/
theorem baseChange_hom_ext_of_basePoints [IsSepClosed K]
    {H G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom]
    {f g : (GroupScheme.baseChange (algebraBaseMap F K)).obj H ⟶
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G}
    (h : ∀ t, basePoints F K G (t ≫ f.hom.hom) = basePoints F K G (t ≫ g.hom.hom)) :
    f.hom.hom = g.hom.hom := by
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  exact hom_ext_of_rationalPoints_sepClosed fun p => (basePoints F K G).injective (h p)

end PointExt

section Values

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]

/-- The Tate–Nakayama values of a fixed `κ` are those of a homomorphism `H¹(F, T) → ℂ^×`
(local duality for tori). -/
theorem exists_hom_hasTorusValue_iff (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (κ : fixedDual (torusAction F K T)) :
    ∃ χ : TorusH1 F K T →* ℂˣ, ∀ y v, HasTorusValue F K T κ y v ↔ χ y = v := by
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K T hT
  exact ⟨e (component _ κ), fun y v => (he κ y v).symm⟩

/-- Tate–Nakayama values are natural along homomorphisms of tori (`torusCupDescent`). -/
theorem hasTorusValue_torusH1Map {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (f : T ⟶ U)
    {κ : fixedDual (torusAction F K T)} {κU : fixedDual (torusAction F K U)}
    (hp : IsDualPullback F K f κ κU) {y : TorusH1 F K T} {v : ℂˣ}
    (hv : HasTorusValue F K T κ y v) : HasTorusValue F K U κU (torusH1Map F K f y) v := by
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K U hU κU (torusH1Map F K f y)
  rwa [torusCupDescent F K T U hT hU f κ κU hp y v w hv hw]

end Values

section TorusPart

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The value of a cocharacter of `T_K` followed by the base change of `f : T → T'` is the image
under `f` of its value. -/
theorem cocharacterValue_comp_baseChange {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ T') (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (x : Kˣ) :
    WeilGm.cocharacterValue F K T'
        (CommGroupScheme.groupHom (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f))
        K x =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
        (WeilGm.cocharacterValue F K T (CommGroupScheme.groupHom ν) K x) := by
  change Lie.affineBaseChangeEquiv F K T'.toGrp K (_ ≫ (CommGroupScheme.groupHom ν ≫
    (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f)).hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc, Lie.affineBaseChangeEquiv_target, affinePointsTarget_apply]
  rfl

/-- On `K`-points, `φ⁻¹ ∘ φ` is the identity. -/
theorem affinePointsTarget_inv_hom {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (φ : T ≅ T') (p : affinePoints T.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ.inv) (CommAlgCat.of F K)
      (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) p) = p := by
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom]
  change p ≫ (CommGroupScheme.groupHom (φ.hom ≫ φ.inv)).hom.hom = p
  rw [Iso.hom_inv_id]
  exact (congrArg (p ≫ ·) (Grp.id_hom_hom _)).trans (Category.comp_id p)

/-- On `K`-points, an isomorphism of tori is injective. -/
theorem affinePointsTarget_injective {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (φ : T ≅ T') :
    Function.Injective
      (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)) := by
  intro p q hpq
  rw [← affinePointsTarget_inv_hom φ p, hpq, affinePointsTarget_inv_hom]

/-- The element `x(σ_T)` of `splittingTorusPart` is natural along an isomorphism `φ : T ≅ T'`:
for the `a`-data `α' ↦ a_{α' ∘ φ}` of `T'` and `e' = φ ∘ e`, it is the image of `x(σ_T)`
under `φ`. -/
theorem splittingTorusPart_trans {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (φ : T ≅ T')
    (aData : splitCharacters F K T → Kˣ)
    (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (σ : K ≃ₐ[F] K) :
    splittingTorusPart d
        (fun α => aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α))
        (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) σ =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
        (splittingTorusPart d aData e σ) := by
  classical
  have hinj := affinePointsTarget_injective (K := K) φ
  have hroot : ∀ j, transportedRoot d
      (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) j =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv ≫ transportedRoot d e j :=
    fun j => Category.assoc _ _ _
  have hP : ∀ j j', (transportedRoot d
      (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) j' =
        characterLattice.galoisRepresentation F K T' σ⁻¹ (transportedRoot d
          (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) j)) ↔
      (transportedRoot d e j' =
        characterLattice.galoisRepresentation F K T σ⁻¹ (transportedRoot d e j)) := by
    intro j j'
    rw [hroot, hroot, characterLattice.galoisRepresentation_precompose]
    exact cancel_epi _
  rw [splittingTorusPart, splittingTorusPart, MonoidHom.map_finprod_of_injective _ hinj]
  refine finprod_congr fun j => ?_
  rw [MonoidHom.map_finprod_of_injective _ hinj, finprod_eq_if, finprod_eq_if]
  refine if_congr (and_congr Iff.rfl (forall_congr' fun j' => imp_congr (hP j j') Iff.rfl)) ?_ rfl
  change WeilGm.cocharacterValue F K T' (CommGroupScheme.groupHom
      ((d.toSplitPinning.rootDatum.coroot j ≫ e.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom)) K
      (aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫
        transportedRoot d (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) j)) = _
  rw [cocharacterValue_comp_baseChange, hroot, ← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end TorusPart

section Tits

/-- On points over the base, a normalizing point `n` acts on the torus by `σ`:
`n i(t) n⁻¹ = i(σ(t))`. -/
theorem IsNormalizingPoint.conj_point {S : Scheme.{u}} {G : GroupScheme S}
    {T : CommGroupScheme S} {i : T.toGrp ⟶ G} {n : Over.mk (𝟙 S) ⟶ G.X} {σ : T ≅ T}
    (h : IsNormalizingPoint i n σ) (t : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    n * (t ≫ i.hom.hom) * n⁻¹ = (t ≫ (CommGroupScheme.groupHom σ.hom).hom.hom) ≫ i.hom.hom := by
  have h1 := congrArg (fun f => t ≫ f.hom.hom) h
  simp only [Grp.comp_hom_hom] at h1
  rw [← Category.assoc, comp_innerIso_hom, constantPoint_self] at h1
  rw [h1, Category.assoc]

/-- A Tits element normalizes the torus of the pinning. -/
theorem exists_isNormalizingPoint_of_isTitsElement {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    {w : p.rootDatum.weylGroup}
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} (hn : IsTitsElement p w n) :
    ∃ σ : p.torus ≅ p.torus, IsNormalizingPoint p.inclusion n σ := by
  obtain ⟨l, ns, -, -, hl, rfl⟩ := hn
  induction hl with
  | nil => exact ⟨Iso.refl _, by rw [List.prod_nil]; exact IsNormalizingPoint.one⟩
  | cons h _ ih =>
    obtain ⟨-, -, -, -, -, σ, hσ⟩ := h
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨_, by rw [List.prod_cons]; exact hσ.mul hτ⟩

/-- Conjugation by the inverse of a Tits element preserves the points of the torus of the
pinning. -/
theorem exists_inv_conj_of_isTitsElement {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] (p : SplitPinning G)
    {w : p.rootDatum.weylGroup}
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} (hn : IsTitsElement p w n)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ p.torus.toGrp.X) :
    ∃ t' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ p.torus.toGrp.X,
      n⁻¹ * (t ≫ p.inclusion.hom.hom) * n = t' ≫ p.inclusion.hom.hom := by
  obtain ⟨σ, hσ⟩ := exists_isNormalizingPoint_of_isTitsElement p hn
  refine ⟨t ≫ (CommGroupScheme.groupHom σ.symm.hom).hom.hom, ?_⟩
  have := IsNormalizingPoint.conj_point (IsNormalizingPoint.inv hσ) t
  rwa [inv_inv] at this

end Tits

section SplittingTransport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- On `K`-points, a homomorphism `P → T_K` followed by the base change of `i : T → G` is `i`
applied to the image in `T(K)`. -/
theorem basePoints_groupHom_comp {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) {P : CommGroupScheme (Spec (CommRingCat.of K))}
    (e : P ⟶ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ P.toGrp.X) :
    basePoints F K G (t ≫ (CommGroupScheme.groupHom e ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom) =
      affinePointsTarget T.toGrp i (CommAlgCat.of F K)
        (basePoints F K T.toGrp (t ≫ (CommGroupScheme.groupHom e).hom.hom)) := by
  rw [Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_baseChange]

omit [LocallyOfFiniteType G.X.hom] in
/-- If `φ : T ≅ T'` is the conjugation by `x ∈ G(K)` on `K`-points and `e = Int(h)`, then
`φ ∘ e = Int(x h)`. -/
theorem isConjugatingIso_trans (d : GaloisPinningData F K G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (φ : T ≅ T') (x : affinePoints G (CommAlgCat.of F K))
    (hx : ∀ t, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹)
    {h : affinePoints G (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (he : IsConjugatingIso d i h e) :
    IsConjugatingIso d i' (x * h)
      (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) := by
  intro t
  rw [basePoints_groupHom_comp]
  have h2 : basePoints F K T'.toGrp (t ≫ (CommGroupScheme.groupHom
      (e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ).hom).hom.hom) =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
        (basePoints F K T.toGrp (t ≫ (CommGroupScheme.groupHom e.hom).hom.hom)) := by
    change basePoints F K T'.toGrp (t ≫ (CommGroupScheme.groupHom e.hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.groupHom φ.hom)).hom.hom) = _
    rw [Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_baseChange]
  rw [h2, hx, ← basePoints_groupHom_comp, he t]
  group

/-- Transport of the cocycle of Langlands–Shelstad (2.3) along `φ : T ≅ T'` given on `K`-points
by the conjugation by `x ∈ G(K)`: if `z` satisfies `IsSplittingCocycle` for `T` (with `h` and
`e = Int(h)`) and `z''(σ) = φ(z(σ)) · x σ(x)⁻¹` in `G(K)`, then `z''` satisfies it for `T'`, the
`a`-data `α' ↦ a_{α' ∘ φ}`, `x h` and `φ ∘ e`. -/
theorem isSplittingCocycle_transport (d : GaloisPinningData F K G)
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (φ : T ≅ T') (x : affinePoints G (CommAlgCat.of F K))
    (hx : ∀ t, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹)
    (aData : splitCharacters F K T → Kˣ)
    {z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K))}
    (hz : IsSplittingCocycle d i aData z)
    (z'' : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T'.toGrp (CommAlgCat.of F K)))
    (hz'' : ∀ σ, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) (z''.val σ) =
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
          (z.val σ)) * (x * (σ • x)⁻¹)) :
    IsSplittingCocycle d i'
      (fun α => aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α)) z'' := by
  obtain ⟨h, e, he, hσ⟩ := hz
  refine ⟨x * h, e ≪≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ,
    isConjugatingIso_trans d i i' φ x hx he, fun σ => ?_⟩
  obtain ⟨w, n, t, hn, hh, hzσ⟩ := hσ σ
  set q := (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K)
    (z.val σ))⁻¹ * z''.val σ with hqdef
  have hq : affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) q = x * (σ • x)⁻¹ := by
    rw [hqdef, map_mul, map_inv, hz'' σ]
    group
  set r := affinePointsTarget T'.toGrp (CommGroupScheme.groupHom φ.inv) (CommAlgCat.of F K) q⁻¹
    with hrdef
  have e1 : affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) r =
      q⁻¹ := affinePointsTarget_inv_hom φ.symm q⁻¹
  have hr : affinePointsTarget T.toGrp i (CommAlgCat.of F K) r = x⁻¹ * σ • x := by
    have h3 : affinePointsTarget T.toGrp i (CommAlgCat.of F K) r =
        x⁻¹ * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) q⁻¹ * x := by
      rw [← e1, hx r]
      group
    rw [h3, map_inv, hq]
    group
  set tr := (basePoints F K T.toGrp).symm r ≫ (CommGroupScheme.groupHom e.inv).hom.hom with htrdef
  have e2 : tr ≫ (CommGroupScheme.groupHom e.hom).hom.hom = (basePoints F K T.toGrp).symm r := by
    rw [htrdef, Category.assoc, ← Grp.comp_hom_hom]
    change _ ≫ (CommGroupScheme.groupHom (e.inv ≫ e.hom)).hom.hom = _
    rw [Iso.inv_hom_id]
    exact (congrArg ((basePoints F K T.toGrp).symm r ≫ ·) (Grp.id_hom_hom _)).trans
      (Category.comp_id _)
  have htr : basePoints F K G (tr ≫ d.toSplitPinning.inclusion.hom.hom) =
      h⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) r * h := by
    have h4 := he tr
    rw [basePoints_groupHom_comp, e2, MulEquiv.apply_symm_apply] at h4
    rw [h4]
    group
  obtain ⟨t', ht'⟩ := exists_inv_conj_of_isTitsElement d.toSplitPinning hn tr
  refine ⟨w, n, t' * t, hn, ?_, ?_⟩
  · rw [MonObj.mul_comp, map_mul, ← ht', map_mul, map_mul, map_inv, htr]
    have h5 : basePoints F K G n * ((basePoints F K G n)⁻¹ *
        (h⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) r * h) * basePoints F K G n *
          basePoints F K G (t ≫ d.toSplitPinning.inclusion.hom.hom)) =
        (h⁻¹ * affinePointsTarget T.toGrp i (CommAlgCat.of F K) r * h) *
          (basePoints F K G n * basePoints F K G (t ≫ d.toSplitPinning.inclusion.hom.hom)) := by
      group
    rw [h5, ← hh, hr, smul_mul']
    group
  · rw [splittingTorusPart_trans, hz'' σ, hx, hx, hzσ, smul_mul']
    group

end SplittingTransport

section Choices

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A maximal torus of an affine group is affine. -/
theorem isAffineHom_of_isMaximalTorus [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) :
    IsAffineHom T.toGrp.X.hom := by
  have : IsClosedImmersion i.hom.hom.left := hi.2.1
  rw [← Over.w i.hom.hom]
  infer_instance

/-- The base change of a torus is smooth. -/
theorem smooth_baseChange_of_isTorus {T : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T) : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj T).X.hom := by
  have : Smooth T.X.hom := hT.smooth
  change Smooth (CategoryTheory.Limits.pullback.snd T.X.hom (algebraBaseMap F K))
  infer_instance

/-- The map `T(K) → G(K)` of the maximal torus of a choice is injective. -/
theorem torusPoints_injective (a : AlgebraicFundamentalGroup.Choice F G) :
    Function.Injective (torusPoints F K a) := by
  intro x y hxy
  have : IsClosedImmersion a.inclusion.hom.hom.left := a.isMaximal.2.1
  have : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  exact (cancel_mono a.inclusion.hom.hom).mp hxy

/-- `T_sc → T → G` is `T_sc → G_sc → G` on `K`-points. -/
theorem torusPoints_scToTorus (a : AlgebraicFundamentalGroup.Choice F G)
    (p : affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :
    torusPoints F K a
        (affinePointsTarget _ (CommGroupScheme.groupHom a.scToTorus) (CommAlgCat.of F K) p) =
      coverPoints F K a (scTorusPoints F K a p) := by
  simp only [torusPoints, coverPoints, scTorusPoints, affinePointsTarget_apply, Category.assoc,
    ← Grp.comp_hom_hom, a.scInclusion_comp]

/-- On `K`-points, a composite of homomorphisms is the composite. -/
theorem affinePointsTarget_comp {A B C : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B)
    (g : B ⟶ C) (p : affinePoints A (CommAlgCat.of F K)) :
    affinePointsTarget A (f ≫ g) (CommAlgCat.of F K) p =
      affinePointsTarget B g (CommAlgCat.of F K) (affinePointsTarget A f (CommAlgCat.of F K) p) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

variable [IsAffineHom G.X.hom] (a₀ : AlgebraicFundamentalGroup.Choice F G)
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i')

/-- If on `K`-points `φ : T ≅ T'` and `φ_sc : T_sc ≅ T'_sc` are the conjugation by the same
`y ∈ G_sc(K)`, then `φ ∘ (T_sc → T) = (T'_sc → T') ∘ φ_sc` over `K`. -/
theorem baseChange_scToTorus_transport [IsSepClosure F K] (φ : T ≅ T')
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (y : affinePoints a₀.cover (CommAlgCat.of F K))
    (htorus : ∀ t, torusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ y * torusPoints F K (choiceWithTorus a₀ i hi) t *
        (coverPoints F K a₀ y)⁻¹)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      y * scTorusPoints F K (choiceWithTorus a₀ i hi) t * y⁻¹) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (φsc.hom ≫ (choiceWithTorus a₀ i' hi').scToTorus) =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        ((choiceWithTorus a₀ i hi).scToTorus ≫ φ.hom) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAffineHom T'.toGrp.X.hom := isAffineHom_of_isMaximalTorus hi'
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj
      (choiceWithTorus a₀ i hi).scTorus.toGrp).X.hom :=
    smooth_baseChange_of_isTorus (choiceWithTorus a₀ i hi).scPreimage_isTorus
  suffices h : (GroupScheme.baseChange (algebraBaseMap F K)).map
      (CommGroupScheme.groupHom (φsc.hom ≫ (choiceWithTorus a₀ i' hi').scToTorus)) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map
        (CommGroupScheme.groupHom ((choiceWithTorus a₀ i hi).scToTorus ≫ φ.hom)) from
    congrArg Additive.ofMul h
  apply Grp.hom_ext
  apply baseChange_hom_ext_of_basePoints
  intro t
  rw [basePoints_comp_baseChange, basePoints_comp_baseChange]
  apply torusPoints_injective (choiceWithTorus a₀ i' hi')
  change torusPoints F K (choiceWithTorus a₀ i' hi') (affinePointsTarget _
      (CommGroupScheme.groupHom φsc.hom ≫
        CommGroupScheme.groupHom (choiceWithTorus a₀ i' hi').scToTorus) _ _) =
    torusPoints F K (choiceWithTorus a₀ i' hi') (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i hi).scToTorus ≫
        CommGroupScheme.groupHom φ.hom) _ _)
  rw [affinePointsTarget_comp, affinePointsTarget_comp, torusPoints_scToTorus, hsc, htorus,
    torusPoints_scToTorus]
  simp only [coverPoints, map_mul, map_inv]

/-- The inverse form of `baseChange_scToTorus_transport`:
`(T_sc → T) ∘ φ_sc⁻¹ = φ⁻¹ ∘ (T'_sc → T')` over `K`. -/
theorem baseChange_scToTorus_transport_inv [IsSepClosure F K] (φ : T ≅ T')
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (y : affinePoints a₀.cover (CommAlgCat.of F K))
    (htorus : ∀ t, torusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ y * torusPoints F K (choiceWithTorus a₀ i hi) t *
        (coverPoints F K a₀ y)⁻¹)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      y * scTorusPoints F K (choiceWithTorus a₀ i hi) t * y⁻¹) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.inv ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i hi).scToTorus =
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i' hi').scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv := by
  have k := baseChange_scToTorus_transport a₀ hi hi' φ φsc y htorus hsc
  rw [Functor.map_comp, Functor.map_comp] at k
  calc _ = (CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.inv ≫
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i hi).scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv := by
        rw [Category.assoc, ← Functor.map_comp (CommGroupScheme.baseChange (algebraBaseMap F K))
          φ.hom φ.inv, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    _ = _ := by
        rw [← k, ← Category.assoc, ← Category.assoc,
          ← Functor.map_comp (CommGroupScheme.baseChange (algebraBaseMap F K)) φsc.inv φsc.hom,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Choices

section Roots

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- If `φ : T ≅ T'` is on `K`-points the conjugation by `x ∈ G(K)`, then over `K`,
`Int(x) ∘ i = i' ∘ φ`. -/
theorem baseChange_comp_innerIso [IsSepClosed K]
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (hT : IsTorus T.toGrp) (φ : T ≅ T') (x : affinePoints G (CommAlgCat.of F K))
    (hx : ∀ t, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹) :
    (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((basePoints F K G).symm x)).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i' := by
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp).X.hom :=
    smooth_baseChange_of_isTorus hT
  apply Grp.hom_ext
  apply baseChange_hom_ext_of_basePoints
  intro t
  rw [basePoints_comp_baseChange_innerIso]
  change _ = basePoints F K G (t ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
    (CommGroupScheme.groupHom φ.hom) ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i').hom.hom)
  rw [Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_baseChange, basePoints_comp_baseChange,
    hx]

/-- Roots are transported along an isomorphism `φ : T ≅ T'` that is on `K`-points the
conjugation by some `x ∈ G(K)`: `α'` is a root of `T'` iff `α' ∘ φ_K` is a root of `T`. -/
theorem mem_rootFinset_transport_iff [IsSepClosed K]
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (hT : IsTorus T.toGrp) (φ : T ≅ T') (x : affinePoints G (CommAlgCat.of F K))
    (hx : ∀ t, affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹)
    (α' : splitCharacters F K T') :
    α' ∈ rootFinset K i' ↔
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α' ∈ rootFinset K i := by
  classical
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
    change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  have hsq := baseChange_comp_innerIso i i' hT φ x hx
  have himg : characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) ''
      rootSet K i = rootSet K i' :=
    roots_image_of_transport _ _ hsq
  have hmem : α' ∈ rootSet K i' ↔
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α' ∈ rootSet K i := by
    have h1 := roots_mem_of_transport_iff
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ) _ hsq
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α')
    have h2 : characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso φ)
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α') = α' := by
      rw [characterLattice.congr_apply, Functor.mapIso_inv, ← Category.assoc, ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [h2] at h1
    exact h1
  by_cases hfin : (rootSet K i).Finite
  · have hfin' : (rootSet K i').Finite := himg ▸ hfin.image _
    rw [mem_rootFinset hfin, mem_rootFinset hfin']
    exact hmem
  · have hfin' : ¬ (rootSet K i').Finite := by
      rw [← himg, Set.finite_image_iff (characterLattice.congr _).injective.injOn]
      exact hfin
    simp [rootFinset, hfin, hfin']

/-- `a`-data are transported along an isomorphism `φ : T ≅ T'` over `F` to the `a`-data
`α' ↦ a_{α' ∘ φ}`, for sets of roots that correspond under `φ`. -/
theorem isADatum_transport {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (φ : T ≅ T')
    {R : Finset (splitCharacters F K T)} {R' : Finset (splitCharacters F K T')}
    (hR : ∀ α', α' ∈ R' ↔ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α' ∈ R)
    {aData : splitCharacters F K T → Kˣ}
    (ha : IsADatum (characterLattice.galoisRepresentation F K T) R aData) :
    IsADatum (characterLattice.galoisRepresentation F K T') R'
      (fun α => aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α)) where
  galois σ α hα := by
    rw [← characterLattice.galoisRepresentation_precompose F K φ.hom σ α]
    exact ha.galois σ _ ((hR α).mp hα)
  neg α hα := by
    rw [Preadditive.comp_neg]
    exact ha.neg _ ((hR α).mp hα)

end Roots

section Cocycles

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Every fixed point of the dual torus of `U` pulls back along `f : T → U`. -/
theorem exists_isDualPullback {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (κU : fixedDual (torusAction F K U)) :
    ∃ κ : fixedDual (torusAction F K T), IsDualPullback F K f κ κU := by
  let g := CommGroupScheme.postcompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)
    (Gm (Spec (CommRingCat.of K)))
  refine ⟨⟨κU.val.comp g.toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro σ x
  exact (congrArg (fun a => κU.val (Multiplicative.ofAdd a))
    (cocharacterLattice.galoisRepresentation_postcompose F K f σ x).symm).trans
      (κU.property σ (g x))

/-- On `K`-points, a homomorphism of commutative group schemes over `F` commutes with the action
of `Aut(K/F)`. -/
theorem affinePointsTarget_smul {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U)
    (σ : K ≃ₐ[F] K) (p : affinePoints T.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) (σ • p) =
      σ • affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) p := by
  change (_ ≫ p) ≫ (CommGroupScheme.groupHom f).hom.hom =
    _ ≫ p ≫ (CommGroupScheme.groupHom f).hom.hom
  rw [Category.assoc]

section Classes

variable {Γ M N : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup M] [MulDistribMulAction Γ M]
  [CommGroup N] [MulDistribMulAction Γ N]

/-- The product of locally constant cocycles is locally constant. -/
theorem isLocallyConstant_mulCocycle {z t : TwistedConjugacy.Cocycle Γ M}
    (hz : IsLocallyConstant z.val) (ht : IsLocallyConstant t.val) :
    IsLocallyConstant (mulCocycle z t).val :=
  hz.mul ht

/-- The inverse of a locally constant cocycle is locally constant. -/
theorem isLocallyConstant_invCocycle {z : TwistedConjugacy.Cocycle Γ M}
    (hz : IsLocallyConstant z.val) : IsLocallyConstant (invCocycle z).val :=
  hz.inv

/-- The image of a locally constant cocycle under an equivariant homomorphism is locally
constant. -/
theorem isLocallyConstant_mapCocycle (f : M →* N) (hf : ∀ (σ : Γ) (g : M), f (σ • g) = σ • f g)
    (z : TwistedConjugacy.Cocycle Γ M) (hz : IsLocallyConstant z.val) :
    IsLocallyConstant (mapCocycle f hf z).val :=
  hz.comp f

/-- The class of a product of cocycles is the product of the classes. -/
theorem lcClass_mulCocycle_eq (z t : TwistedConjugacy.Cocycle Γ M) (hz : IsLocallyConstant z.val)
    (ht : IsLocallyConstant t.val) :
    lcClass (mulCocycle z t) (isLocallyConstant_mulCocycle hz ht) = lcClass z hz * lcClass t ht :=
  rfl

/-- The class of the inverse of a cocycle is the inverse of the class. -/
theorem lcClass_invCocycle_eq (z : TwistedConjugacy.Cocycle Γ M) (hz : IsLocallyConstant z.val) :
    lcClass (invCocycle z) (isLocallyConstant_invCocycle hz) = (lcClass z hz)⁻¹ :=
  rfl

end Classes

/-- `torusH1Map` sends the class of a cocycle to the class of its image. -/
theorem torusH1Map_lcClass_eq_mapCocycle {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ U)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val) :
    torusH1Map F K f (lcClass z hz) =
      lcClass (mapCocycle _ (affinePointsTarget_smul f) z)
        (isLocallyConstant_mapCocycle _ (affinePointsTarget_smul f) z hz) :=
  rfl

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- When the centralizer of `γ_T` in `G(K)` lies in `T(K)`, two elements of `G_sc(K)` that
conjugate `γ_G` to `γ_T` differ by a point of `T_sc(K)`. -/
theorem exists_scTorusPoints_eq_mul_inv (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (hreg : CentralizerLeTorus F K a γT)
    {h h' : affinePoints a.cover (CommAlgCat.of F K)}
    (hconj : coverPoints F K a h * GaloisPoint.extend F K G γG * (coverPoints F K a h)⁻¹ =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT))
    (hconj' : coverPoints F K a h' * GaloisPoint.extend F K G γG * (coverPoints F K a h')⁻¹ =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT)) :
    ∃ s, scTorusPoints F K a s = h' * h⁻¹ := by
  have hcomm : coverPoints F K a (h' * h⁻¹) *
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) *
        coverPoints F K a (h' * h⁻¹) := by
    calc coverPoints F K a (h' * h⁻¹) *
          torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT)
        = coverPoints F K a (h' * h⁻¹) * (coverPoints F K a h * GaloisPoint.extend F K G γG *
            (coverPoints F K a h)⁻¹) := by rw [hconj]
      _ = (coverPoints F K a h' * GaloisPoint.extend F K G γG * (coverPoints F K a h')⁻¹) *
            coverPoints F K a (h' * h⁻¹) := by
          simp only [map_mul, map_inv]
          group
      _ = torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) *
            coverPoints F K a (h' * h⁻¹) := by rw [hconj']
  obtain ⟨t0, ht0⟩ := hreg _ hcomm
  exact exists_scTorusPoints_eq F K a (h' * h⁻¹) t0 ht0.symm

end Cocycles

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a₀ : AlgebraicFundamentalGroup.Choice F G)
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {i' : T'.toGrp ⟶ G}
  (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i')

omit [IsAffineHom G.X.hom] in
/-- The value at `σ` of the cocycle `φ_sc(z) · φ_sc(z₃)⁻¹ · z₂` of
`isSplittingInvariant_transport`, in `G_sc(K)`: it is `φ_sc(z(σ)) · x σ(x)⁻¹`. -/
theorem transport_cocycle_value
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      x * scTorusPoints F K (choiceWithTorus a₀ i hi) t * x⁻¹)
    (z z₃ : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K)))
    (h₃ : affinePoints a₀.cover (CommAlgCat.of F K))
    (hz₃h : ∀ σ : K ≃ₐ[F] K,
      scTorusPoints F K (choiceWithTorus a₀ i hi) (z₃.val σ) = h₃ * (σ • h₃)⁻¹)
    (z₂ : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ i' hi').scTorus.toGrp (CommAlgCat.of F K)))
    (hz₂h : ∀ σ : K ≃ₐ[F] K,
      scTorusPoints F K (choiceWithTorus a₀ i' hi') (z₂.val σ) = (x * h₃) * (σ • (x * h₃))⁻¹)
    (σ : K ≃ₐ[F] K) :
    scTorusPoints F K (choiceWithTorus a₀ i' hi') ((mulCocycle (mulCocycle
        (mapCocycle _ (affinePointsTarget_smul φsc.hom) z)
        (invCocycle (mapCocycle _ (affinePointsTarget_smul φsc.hom) z₃))) z₂).val σ) =
      scTorusPoints F K (choiceWithTorus a₀ i' hi')
          (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K)
            (z.val σ)) * (x * (σ • x)⁻¹) := by
  change scTorusPoints F K (choiceWithTorus a₀ i' hi')
      (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) (z.val σ) *
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K)
          (z₃.val σ))⁻¹ * z₂.val σ) = _
  rw [map_mul, map_mul, map_inv, hx (z₃.val σ), hz₃h σ, hz₂h σ, smul_mul']
  group

omit [IsAffineHom G.X.hom] in
/-- Transport of the splitting invariant of `T_sc` to `T'_sc` (Langlands–Shelstad Lemma 3.2.B):
let `φ_sc : T_sc ≅ T'_sc` be on `K`-points the conjugation by `x ∈ G_sc(K)`, let `z` satisfy
`IsSplittingCocycle` for `T_sc` and the `a`-data `aSc`, and let `z₃` and `z₂` be the cocycles
`σ ↦ h₃ σ(h₃)⁻¹` and `σ ↦ (x h₃) σ(x h₃)⁻¹`. Then
`φ_sc(z) · φ_sc(z₃)⁻¹ · z₂` satisfies `IsSplittingCocycle` for `T'_sc` and the `a`-data
`α' ↦ aSc(α' ∘ φ_sc)`, so its class `φ_sc[z] · φ_sc[z₃]⁻¹ · [z₂]` is a splitting invariant. -/
theorem isSplittingInvariant_transport [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (d : GaloisPinningData F K a₀.cover)
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      x * scTorusPoints F K (choiceWithTorus a₀ i hi) t * x⁻¹)
    (aSc : splitCharacters F K (choiceWithTorus a₀ i hi).scTorus → Kˣ)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val)
    (hzs : IsSplittingCocycle d (choiceWithTorus a₀ i hi).scInclusion aSc z)
    (z₃ : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K)))
    (hz₃ : IsLocallyConstant z₃.val) (h₃ : affinePoints a₀.cover (CommAlgCat.of F K))
    (hz₃h : ∀ σ : K ≃ₐ[F] K,
      scTorusPoints F K (choiceWithTorus a₀ i hi) (z₃.val σ) = h₃ * (σ • h₃)⁻¹)
    (z₂ : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints (choiceWithTorus a₀ i' hi').scTorus.toGrp (CommAlgCat.of F K)))
    (hz₂ : IsLocallyConstant z₂.val)
    (hz₂h : ∀ σ : K ≃ₐ[F] K,
      scTorusPoints F K (choiceWithTorus a₀ i' hi') (z₂.val σ) = (x * h₃) * (σ • (x * h₃))⁻¹) :
    IsSplittingInvariant d (choiceWithTorus a₀ i' hi').scInclusion
      (fun α => aSc ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.hom ≫ α))
      (torusH1Map F K φsc.hom (lcClass z hz) * (torusH1Map F K φsc.hom (lcClass z₃ hz₃))⁻¹ *
        lcClass z₂ hz₂) := by
  refine ⟨_, isLocallyConstant_mulCocycle (isLocallyConstant_mulCocycle
      (isLocallyConstant_mapCocycle _ (affinePointsTarget_smul φsc.hom) z hz)
      (isLocallyConstant_invCocycle
        (isLocallyConstant_mapCocycle _ (affinePointsTarget_smul φsc.hom) z₃ hz₃))) hz₂,
    isSplittingCocycle_transport d _ _ φsc x hx aSc hzs _
      (fun σ => transport_cocycle_value a₀ hi hi' φsc x hx z z₃ h₃ hz₃h z₂ hz₂h σ), ?_⟩
  rw [torusH1Map_lcClass_eq_mapCocycle, torusH1Map_lcClass_eq_mapCocycle,
    ← lcClass_invCocycle_eq, ← lcClass_mulCocycle_eq, ← lcClass_mulCocycle_eq]

/-- The `Aut(K/F)`-fixed restriction of `s_T` to `X_*(T_sc)` is carried to the fixed restriction
of `s_T ∘ φ⁻¹` to `X_*(T'_sc)`, and the two correspond under `φ_sc` (`IsDualPullback`). -/
theorem exists_fixedDual_transport [IsSepClosure F K] (φ : T ≅ T')
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (y : affinePoints a₀.cover (CommAlgCat.of F K))
    (htorus : ∀ t, torusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ y * torusPoints F K (choiceWithTorus a₀ i hi) t *
        (coverPoints F K a₀ y)⁻¹)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      y * scTorusPoints F K (choiceWithTorus a₀ i hi) t * y⁻¹)
    (sT : Multiplicative ((choiceWithTorus a₀ i hi).lattice K) →* ℂˣ)
    (κ : fixedDual (torusAction F K (choiceWithTorus a₀ i hi).scTorus))
    (hκ : κ.val = scRestriction F K (choiceWithTorus a₀ i hi) sT) :
    ∃ κ' : fixedDual (torusAction F K (choiceWithTorus a₀ i' hi').scTorus),
      κ'.val = scRestriction F K (choiceWithTorus a₀ i' hi')
          (sT.comp (cocharacterMap F K φ.inv).toMultiplicative) ∧
        IsDualPullback F K φsc.hom κ κ' := by
  have key := baseChange_scToTorus_transport_inv a₀ hi hi' φ φsc y htorus hsc
  obtain ⟨κ', hp⟩ := exists_isDualPullback (K := K) φsc.inv κ
  refine ⟨κ', MonoidHom.ext fun m => ?_, fun ν => ?_⟩
  · have e := hp (Multiplicative.toAdd m)
    change κ'.val (Multiplicative.ofAdd (Multiplicative.toAdd m)) =
      sT (Multiplicative.ofAdd ((Multiplicative.toAdd m ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i' hi').scToTorus) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.inv))
    rw [e, hκ]
    change sT (Multiplicative.ofAdd ((Multiplicative.toAdd m ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.inv) ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i hi).scToTorus)) = _
    rw [Category.assoc, Category.assoc, key]
  · rw [hp, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]

omit [IsAffineHom G.X.hom] in
/-- Conjugation of a point of a torus by another point of the same torus is trivial, read in
`G_sc(K)` through `T_sc(K) → G_sc(K)`. -/
theorem scTorusPoints_conj_eq (a : AlgebraicFundamentalGroup.Choice F G)
    (r t : affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :
    scTorusPoints F K a r * scTorusPoints F K a t * (scTorusPoints F K a r)⁻¹ =
      scTorusPoints F K a t := by
  rw [← map_inv, ← map_mul, ← map_mul, mul_comm r t, mul_inv_cancel_right]

omit [IsAffineHom G.X.hom] in
/-- If `h, h₃` conjugate `γ_G` to `γ_T`, `h', h₂` conjugate `γ_G` to `γ_{T'}`, the centralizers
of `γ_T` and `γ_{T'}` lie in the tori, and `φ_sc` is on `K`-points the conjugation by `h' h⁻¹`,
then `φ_sc` is also the conjugation by `h₂ h₃⁻¹`. -/
theorem scTorus_transport_conj (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hreg : CentralizerLeTorus F K (choiceWithTorus a₀ i hi) γT)
    (hreg' : CentralizerLeTorus F K (choiceWithTorus a₀ i' hi') γT')
    {h h' h₂ h₃ : affinePoints a₀.cover (CommAlgCat.of F K)}
    (hconj : coverPoints F K a₀ h * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (hconj' : coverPoints F K a₀ h' * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h')⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i' hi') (GaloisPoint.extend F K T'.toGrp γT'))
    (hconj₃ : coverPoints F K a₀ h₃ * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h₃)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (hconj₂ : coverPoints F K a₀ h₂ * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h₂)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i' hi') (GaloisPoint.extend F K T'.toGrp γT'))
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      (h' * h⁻¹) * scTorusPoints F K (choiceWithTorus a₀ i hi) t * (h' * h⁻¹)⁻¹)
    (t : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K)) :
    scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      (h₂ * h₃⁻¹) * scTorusPoints F K (choiceWithTorus a₀ i hi) t * (h₂ * h₃⁻¹)⁻¹ := by
  obtain ⟨r, hr⟩ := exists_scTorusPoints_eq_mul_inv (choiceWithTorus a₀ i hi) γG γT hreg
    hconj hconj₃
  obtain ⟨s, hs⟩ := exists_scTorusPoints_eq_mul_inv (choiceWithTorus a₀ i' hi') γG γT' hreg'
    hconj' hconj₂
  have e₂ : h₂ = scTorusPoints F K (choiceWithTorus a₀ i' hi') s * h' := by
    rw [hs, inv_mul_cancel_right]
  have e₃ : h₃ = scTorusPoints F K (choiceWithTorus a₀ i hi) r * h := by
    rw [hr, inv_mul_cancel_right]
  have c₁ := scTorusPoints_conj_eq (choiceWithTorus a₀ i hi) r⁻¹ t
  rw [map_inv] at c₁
  rw [e₂, e₃]
  symm
  calc scTorusPoints F K (choiceWithTorus a₀ i' hi') s * h' *
        (scTorusPoints F K (choiceWithTorus a₀ i hi) r * h)⁻¹ *
        scTorusPoints F K (choiceWithTorus a₀ i hi) t *
        (scTorusPoints F K (choiceWithTorus a₀ i' hi') s * h' *
          (scTorusPoints F K (choiceWithTorus a₀ i hi) r * h)⁻¹)⁻¹
      = scTorusPoints F K (choiceWithTorus a₀ i' hi') s * ((h' * h⁻¹) *
          ((scTorusPoints F K (choiceWithTorus a₀ i hi) r)⁻¹ *
            scTorusPoints F K (choiceWithTorus a₀ i hi) t *
            ((scTorusPoints F K (choiceWithTorus a₀ i hi) r)⁻¹)⁻¹) * (h' * h⁻¹)⁻¹) *
          (scTorusPoints F K (choiceWithTorus a₀ i' hi') s)⁻¹ := by group
    _ = _ := by rw [c₁, ← hsc t, scTorusPoints_conj_eq]

/-- Transport of `Δ_I Δ_III₁` (Langlands–Shelstad Lemmas 3.2.B and 3.4.A), for a quasi-split
choice: values `v₁` of `Δ_I` and `v₃` of `Δ_III₁` for the torus `T`, its `a`-data and `s_T`
give values `v₁'` and `v₃'` for `T'`, the transported `a`-data and `s_T ∘ φ⁻¹`, with
`v₁' v₃' = v₁ v₃`. Here `φ` and `φ_sc` are on `K`-points the conjugation by `h' h⁻¹`. -/
theorem deltaIDeltaIIIOne_transport [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K] [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F)) (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hreg : CentralizerLeTorus F K (choiceWithTorus a₀ i hi) γT)
    (hreg' : CentralizerLeTorus F K (choiceWithTorus a₀ i' hi') γT')
    (h h' : affinePoints a₀.cover (CommAlgCat.of F K)) (φ : T ≅ T')
    (φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus)
    (hconj : coverPoints F K a₀ h * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h)⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i hi) (GaloisPoint.extend F K T.toGrp γT))
    (hconj' : coverPoints F K a₀ h' * GaloisPoint.extend F K G γG * (coverPoints F K a₀ h')⁻¹ =
      torusPoints F K (choiceWithTorus a₀ i' hi') (GaloisPoint.extend F K T'.toGrp γT'))
    (htorus : ∀ t, torusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
      coverPoints F K a₀ (h' * h⁻¹) * torusPoints F K (choiceWithTorus a₀ i hi) t *
        (coverPoints F K a₀ (h' * h⁻¹))⁻¹)
    (hsc : ∀ t, scTorusPoints F K (choiceWithTorus a₀ i' hi')
        (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
      (h' * h⁻¹) * scTorusPoints F K (choiceWithTorus a₀ i hi) t * (h' * h⁻¹)⁻¹)
    (hinv' : ∃ y, IsInvariantClass F K (choiceWithTorus a₀ i' hi') γG γT' y)
    (aData : splitCharacters F K T → Kˣ)
    (sT : Multiplicative ((choiceWithTorus a₀ i hi).lattice K) →* ℂˣ) (v₁ v₃ : ℂˣ)
    (hv₁ : IsDeltaIValue F K (choiceWithTorus a₀ i hi) dsc aData sT v₁)
    (hv₃ : IsDeltaIIIOneValue F K (choiceWithTorus a₀ i hi) γG γT sT v₃) :
    ∃ v₁' v₃' : ℂˣ,
      IsDeltaIValue F K (choiceWithTorus a₀ i' hi') dsc
          (fun α => aData ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α))
          (sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₁' ∧
        IsDeltaIIIOneValue F K (choiceWithTorus a₀ i' hi') γG γT'
          (sT.comp (cocharacterMap F K φ.inv).toMultiplicative) v₃' ∧
        v₁' * v₃' = v₁ * v₃ := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨hd, ha, aSc, c₁, κ, haSc, ⟨z, hz, hzs, rfl⟩, hκ, hv₁⟩ := hv₁
  obtain ⟨c₃, κ₃, ⟨z₃, hz₃, ⟨h₃, hconj₃, hz₃h⟩, rfl⟩, hκ₃, hv₃⟩ := hv₃
  obtain ⟨_, z₂, hz₂, ⟨h₂, hconj₂, hz₂h⟩, rfl⟩ := hinv'
  obtain rfl : κ = κ₃ := Subtype.ext (hκ.trans hκ₃.symm)
  have hx := scTorus_transport_conj a₀ hi hi' γG γT γT' hreg hreg' hconj hconj' hconj₃ hconj₂
    φsc hsc
  have hz₂h' : ∀ σ : K ≃ₐ[F] K, scTorusPoints F K (choiceWithTorus a₀ i' hi') (z₂.val σ) =
      ((h₂ * h₃⁻¹) * h₃) * (σ • ((h₂ * h₃⁻¹) * h₃))⁻¹ := by
    intro σ
    rw [inv_mul_cancel_right]
    exact hz₂h σ
  have hsplit := isSplittingInvariant_transport a₀ hi hi' dsc φsc (h₂ * h₃⁻¹) hx aSc z hz hzs
    z₃ hz₃ h₃ hz₃h z₂ hz₂ hz₂h'
  obtain ⟨κ', hκ', hp⟩ := exists_fixedDual_transport a₀ hi hi' φ φsc (h' * h⁻¹) htorus hsc sT κ hκ
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff _ (choiceWithTorus a₀ i' hi').scPreimage_isTorus κ'
  have hA := (hχ _ _).mp (hasTorusValue_torusH1Map (choiceWithTorus a₀ i hi).scPreimage_isTorus
    (choiceWithTorus a₀ i' hi').scPreimage_isTorus φsc.hom hp hv₁)
  have hB := (hχ _ _).mp (hasTorusValue_torusH1Map (choiceWithTorus a₀ i hi).scPreimage_isTorus
    (choiceWithTorus a₀ i' hi').scPreimage_isTorus φsc.hom hp hv₃)
  have hR := mem_rootFinset_transport_iff i i' hi.1 φ (coverPoints F K a₀ (h' * h⁻¹)) htorus
  refine ⟨χ (torusH1Map F K φsc.hom (lcClass z hz) * (torusH1Map F K φsc.hom (lcClass z₃ hz₃))⁻¹ *
      lcClass z₂ hz₂), (χ (lcClass z₂ hz₂))⁻¹,
    ⟨hd, isADatum_transport φ hR ha, _, _, κ', fun α hα => ?_, hsplit, hκ', (hχ _ _).mpr rfl⟩,
    ⟨lcClass z₂ hz₂, κ', ⟨z₂, hz₂, ⟨h₂, hconj₂, hz₂h⟩, rfl⟩, hκ', (hχ _ _).mpr (inv_inv _).symm⟩,
    ?_⟩
  · beta_reduce
    rw [← haSc _ ((hR α).mp hα)]
    change aSc ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φsc.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i' hi').scToTorus ≫ α) =
      aSc ((CommGroupScheme.baseChange (algebraBaseMap F K)).map
          (choiceWithTorus a₀ i hi).scToTorus ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom ≫ α)
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      baseChange_scToTorus_transport a₀ hi hi' φ φsc _ htorus hsc]
  · rw [map_mul, map_mul, map_inv, hA, hB, inv_inv, mul_inv_cancel_right]

end Transport

namespace Weil

/-- Transport of `Δ_I Δ_III₁` along isomorphisms satisfying `IsChoiceTransport`
(Langlands–Shelstad Lemmas 3.2.B and 3.4.A): `Weil.DeltaIDeltaIIIOneTransportStatement` holds. -/
theorem deltaIDeltaIIIOneTransport : Weil.DeltaIDeltaIIIOneTransportStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH _
    γH γG c c' _ _ hc' hT hT' _ _ h h' φ φsc ψ hφ v₁ v₃ hv₁ hv₃
  obtain ⟨_, y, _, hy, _⟩ := hc'.deltaIIIOne
  exact deltaIDeltaIIIOne_transport a₀ c.isMaximal c'.isMaximal dsc γG c.image c'.image hT hT'
    h h' φ φsc hφ.conj hφ.conj' hφ.torus hφ.scTorus ⟨y, hy⟩ c.aData c.sT v₁ v₃ hv₁ hv₃

end Weil

end Langlands.Endoscopy.TransferFactor
