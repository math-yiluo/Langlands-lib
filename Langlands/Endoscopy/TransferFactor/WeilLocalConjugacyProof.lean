import Langlands.Endoscopy.TransferFactor.WeilLocalConjugacy
import Langlands.Endoscopy.TransferFactor.WeilRelativeIndependence
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization
import Langlands.Endoscopy.TransferFactor.StronglyRegularConjugate
import Langlands.Endoscopy.TransferFactor.DualSimpleUniqueness
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothProof
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity

/-! # Rational and stable conjugacy for the quasi-split factor -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj Pointwise
open Multiplicative

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace LocalConjugacy

section Central

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n}
  {s : W → ComplexGL L.n}

private theorem central_coroot (h : IsDualSplitting L.group P b j x s)
    {t : Multiplicative Y →* ℂˣ} (ht : j t ∈ center L.toMatrixLGroup)
    (i : I) : t (ofAdd (P.coroot i)) = 1 := by
  obtain ⟨f, hne, hf⟩ := (h.roots_eq _ (P.ne_zero' i)).2 ⟨i, rfl⟩
  let r : ℂ := t (ofAdd (P.coroot i))
  by_contra hnot
  have hr : r - 1 ≠ 0 := sub_ne_zero.mpr fun eq => hnot (Units.ext eq)
  apply hne
  refine MonoidHom.ext fun d => ?_
  let a := toAdd d / (r - 1)
  have hcomm : f (ofAdd a) * j t = j t * f (ofAdd a) :=
    (Subgroup.mem_centralizer_iff.mp ht.2) _ (hf.1 (ofAdd a))
  have hfix : f (ofAdd (r * a)) = f (ofAdd a) := by
    have hact := hf.2 t (ofAdd a)
    rw [← hcomm, mul_inv_cancel_right, toAdd_ofAdd] at hact
    exact hact.symm
  have ha : r * a = a + toAdd d := by
    dsimp [a]
    field_simp
    ring
  rw [ha, ofAdd_add, ofAdd_toAdd, map_mul] at hfix
  exact mul_left_cancel (hfix.trans (mul_one _).symm)

open AlgebraicFundamentalGroup

private theorem restriction_trivial {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (a : Choice F G) [IsAffineHom a.cover.X.hom]
    [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (t : Multiplicative (a.lattice K) →* ℂˣ) (ht : ∀ i, t (ofAdd (P.coroot i)) = 1) :
    scRestriction F K a t = 1 := by
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hC.smooth
  have hi := a.scInclusion_isMaximalTorus
  have hmax := (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hi.1 hi.2.1).mp hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hi.1
  have hCK := hC.baseChange_fieldPoint (algebraBaseMap F K)
  obtain ⟨J, _, Q, hQ, hred⟩ := rootDatumExistence K _ hCK _ hsplit _ hmax
  obtain ⟨v, hv⟩ := scRootPullback F K G hG a I J P Q hP hQ
  have hsc := (a.isCover.fieldBaseChange K).isSimplyConnectedCover.isSimplyConnected
  have hspan := splitSimplyConnectedCorootSpan K _ hsc _ hsplit _ hmax J Q hQ hred
  refine MonoidHom.ext fun y => ?_
  have hy : toAdd y ∈ Submodule.span ℤ (Set.range Q.coroot) := by
    change toAdd y ∈ Q.corootSpan ℤ
    rw [hspan]
    trivial
  change scRestriction F K a t (ofAdd (toAdd y)) = 1
  generalize toAdd y = m at hy ⊢
  induction hy using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k, rfl⟩ := hm
    obtain ⟨i, rfl⟩ := v.surjective k
    change t (ofAdd (a.corootMap K (Q.coroot (v i)))) = 1
    rw [(hv i).2, ht]
  | zero => simp
  | add m n _ _ hm hn => rw [ofAdd_add, map_mul, hm, hn, one_mul]
  | smul r m _ hm => rw [ofAdd_zsmul, map_zpow, hm, one_zpow]

end Central

section Fixed

variable {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {I X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing I ℤ X Y} {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n}
  {s : W → ComplexGL L.n}

private theorem tits_mem {D : StandardEndoscopicDatum L}
    (h : IsDualSplitting D.group P b j x s) {ω : P.weylGroup} {m : ComplexGL L.n}
    (hm : IsDualTitsElement D.group P b j x ω m) : (m, (1 : W)) ∈ D.group := by
  obtain ⟨l, ms, -, -, hs, rfl⟩ := hm
  induction l generalizing ms with
  | nil => cases hs; exact D.group.one_mem
  | cons i l ih =>
    cases hs with
    | cons hi ht => simpa using D.group.mul_mem (hi.mem (h.root_hom i i.property)) (ih _ ht)

private theorem commutes {L : TwistedMatrixLGroup W} (D : EndoscopicDatum L 1) {z : ComplexGL L.n}
    (hz : ∀ a ∈ L.group, D.cocycle a.2 = (1 : W → ComplexGL L.n) a.2 *
      (z * (a.1 * z⁻¹ * a.1⁻¹))) {m : ComplexGL L.n} {w : W} (hm : (m, w) ∈ D.group) :
    m * (z⁻¹ * D.s) * m⁻¹ = z⁻¹ * D.s := by
  have h := congrArg Prod.fst (D.conj _ hm)
  change D.s * m * D.s⁻¹ = D.cocycle w * m at h
  rw [hz _ (D.le hm)] at h
  change D.s * m * D.s⁻¹ = 1 * (z * (m * z⁻¹ * m⁻¹)) * m at h
  rw [one_mul, mul_assoc z, inv_mul_cancel_right] at h
  calc m * (z⁻¹ * D.s) * m⁻¹ = z⁻¹ * (z * (m * z⁻¹)) * D.s * m⁻¹ := by group
    _ = z⁻¹ * D.s := by rw [← h]; group

omit [TopologicalSpace W] in
private theorem fixed_on_dense {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {q : W →* (K ≃ₐ[F] K)} (hq : DenseRange q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (r : Multiplicative (cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F K)).obj T)) →* ℂˣ)
    (hr : ∀ w : W, r.comp (cocharacterLattice.galoisRepresentation F K T
        (q w)⁻¹).toAddMonoidHom.toMultiplicative = r) :
    r ∈ fixedDual (torusAction F K T) := by
  obtain ⟨E, he⟩ := NormalizerCocycleLift.exists_finiteGalois_torusAction_eq F K T hT
  intro σ y
  obtain ⟨w, τ, hτ, heq⟩ := hq.exists_mem_open
    (E.toIntermediateField.fixingSubgroup_isOpen.leftCoset σ)
    ⟨σ, 1, E.toIntermediateField.fixingSubgroup.one_mem, mul_one σ⟩
  have hv := DFunLike.congr_fun (hr w⁻¹) (ofAdd y)
  rw [map_inv q, inv_inv] at hv
  change r (ofAdd (torusAction F K T (q w) y)) = _ at hv
  change σ * τ = q w at heq
  rw [← heq, map_mul, Module.End.mul_apply, he τ hτ y] at hv
  exact hv

end Fixed

section Rational

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

open CategoryTheory.Limits

private theorem smooth_lift [IsSepClosure F K]
    {X Y : Over (Spec (CommRingCat.of F))} (f : X ⟶ Y)
    [Smooth f.left] [Surjective f.left]
    (y : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)) ⟶ Y) :
    ∃ x, x ≫ f = y := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let Z : Over (Spec (CommRingCat.of K)) := Over.mk (pullback.snd f.left y.left)
  have : Smooth Z.hom := inferInstanceAs (Smooth (pullback.snd f.left y.left))
  have : Surjective Z.hom := inferInstanceAs (Surjective (pullback.snd f.left y.left))
  have hd := AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed K Z
  obtain ⟨z, -⟩ := Z.hom.surjective (⊥ : PrimeSpectrum K)
  have : Nonempty Z.left := ⟨z⟩
  obtain ⟨_, h⟩ := hd.nonempty
  simp only [Set.mem_iUnion, Set.mem_range] at h
  obtain ⟨p, -, -⟩ := h
  have hp : p.left ≫ pullback.snd f.left y.left = 𝟙 _ := p.w
  have he : (p.left ≫ pullback.fst f.left y.left) ≫ f.left = y.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hp, Category.id_comp]
  exact ⟨Over.homMk _ (by rw [← f.w, ← Category.assoc, he, y.w]), Over.OverMorphism.ext he⟩

private theorem factor [IsSepClosure F K] (g : affinePoints G (CommAlgCat.of F K)) :
    ∃ (h : affinePoints a.cover (CommAlgCat.of F K))
      (t : affinePoints a.torus.toGrp (CommAlgCat.of F K)),
      g = coverPoints F K a h * torusPoints F K a t := by
  have hs := derivedCoverTorusProductSmooth F G a.derived a.cover a.torus
    a.derivedInclusion a.covering a.inclusion a.isCover a.isMaximal
  have hv := surjective_subgroupProductMap_of_surjective_first a.covering a.derivedInclusion
    a.inclusion a.isCover.isSimplyConnectedCover.isCentralIsogeny.surjective
    (derivedMaximalTorusProductSurjectivity F G a.derived a.torus a.derivedInclusion a.inclusion
      a.isCover.isConnectedReductive a.isCover.isDerivedSubgroup a.isMaximal)
  obtain ⟨x, hx⟩ := smooth_lift (K := K)
    (subgroupProductMap (a.covering ≫ a.derivedInclusion) a.inclusion) g
  refine ⟨x ≫ CartesianMonoidalCategory.fst _ _, x ≫ CartesianMonoidalCategory.snd _ _, ?_⟩
  rw [← hx, subgroupProductMap, MonObj.comp_mul]
  rfl

private theorem mapped_eq (γG γG' g : affinePoints G (CommAlgCat.of F F))
    (hg : γG' = g * γG * g⁻¹) (δ : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (hreg : CentralizerLeTorus F K a δ)
    {c c' : TorusH1 F K a.scTorus} (hc : IsInvariantClass F K a γG δ c)
    (hc' : IsInvariantClass F K a γG' δ c') :
    torusH1Map F K a.scToTorus c = torusH1Map F K a.scToTorus c' := by
  obtain ⟨z, hz, ⟨h, hy, hzh⟩, rfl⟩ := hc
  obtain ⟨z', hz', ⟨h', hy', hzh'⟩, rfl⟩ := hc'
  let x := GaloisPoint.extend F K G g
  let y := coverPoints F K a h
  let y' := coverPoints F K a h'
  let d := torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp δ)
  have he : y' * (x * GaloisPoint.extend F K G γG * x⁻¹) * y'⁻¹ = d := by
    rw [hg, map_mul, map_mul, map_inv] at hy'
    exact hy'
  have hcomm : y' * x * y⁻¹ * d = d * (y' * x * y⁻¹) := by
    calc y' * x * y⁻¹ * d = y' * x * y⁻¹ * (y * GaloisPoint.extend F K G γG * y⁻¹) := by rw [hy]
      _ = (y' * (x * GaloisPoint.extend F K G γG * x⁻¹) * y'⁻¹) * (y' * x * y⁻¹) := by group
      _ = d * (y' * x * y⁻¹) := by rw [he]
  obtain ⟨t, ht⟩ := hreg _ hcomm
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨t⁻¹, fun σ => ?_⟩
  let f := affinePointsTarget _ (CommGroupScheme.groupHom a.scToTorus) (CommAlgCat.of F K)
  change f (z'.val σ) = (t⁻¹)⁻¹ * f (z.val σ) * σ • t⁻¹
  apply torusPoints_injective a
  have hσ : torusPoints F K a (σ • t) = σ • torusPoints F K a t := by
    change (_ ≫ t) ≫ _ = _ ≫ t ≫ _
    rw [Category.assoc]
  have hπ (w : affinePoints a.cover (CommAlgCat.of F K)) :
      coverPoints F K a (σ • w) = σ • coverPoints F K a w := by
    change (_ ≫ w) ≫ _ = _ ≫ w ≫ _
    rw [Category.assoc]
  have hx : σ • x = x := GaloisPoint.conjugate_extend F K G σ g
  rw [inv_inv, smul_inv', map_mul, map_mul, map_inv, hσ, ht]
  unfold f
  rw [torusPoints_scToTorus, torusPoints_scToTorus, hzh, hzh', map_mul, map_mul,
    map_inv, map_inv, hπ, hπ, smul_mul', smul_mul', hx, smul_inv']
  unfold y y'
  group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]

private theorem rational_value (γG γG' g : affinePoints G (CommAlgCat.of F F))
    (hg : γG' = g * γG * g⁻¹) (δ : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (hreg : CentralizerLeTorus F K a δ)
    (r : fixedDual (torusAction F K a.torus))
    (sT : Multiplicative (a.lattice K) →* ℂˣ)
    (hr : scRestriction F K a r.val = scRestriction F K a sT)
    {v v' : ℂˣ} (hv : IsDeltaIIIOneValue F K a γG δ sT v)
    (hv' : IsDeltaIIIOneValue F K a γG' δ sT v') : v = v' := by
  obtain ⟨c, κ, hc, hκ, hval⟩ := hv
  obtain ⟨c', κ', hc', hκ', hval'⟩ := hv'
  have hp : IsDualPullback F K a.scToTorus κ r := by
    intro y
    rw [hκ, ← hr]
    rfl
  have he : κ' = κ := Subtype.ext (hκ'.trans hκ.symm)
  subst κ'
  have ha := hasTorusValue_torusH1Map a.scPreimage_isTorus a.isMaximal.1 a.scToTorus hp hval
  have hb := hasTorusValue_torusH1Map a.scPreimage_isTorus a.isMaximal.1 a.scToTorus hp hval'
  rw [mapped_eq a γG γG' g hg δ hreg hc hc'] at ha
  exact inv_injective ((existsUnique_hasTorusValue F K a.torus a.isMaximal.1 r _).unique ha hb)

end Rational

section Stable

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {T T' : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Descend conjugation by `h` on the two centralizer tori and embed the first abstract
torus in `H` with its distinguished point mapping to `γH'`. -/
theorem reembed [Smooth H.X.hom] {i : T.toGrp ⟶ H} {i' : T'.toGrp ⟶ H}
    (hi : IsMaximalTorus i) (hi' : IsMaximalTorus i')
    {γH γH' : affinePoints H (CommAlgCat.of F F)}
    (p : affinePoints T.toGrp (CommAlgCat.of F F))
    (p' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hp : affinePointsTarget _ i (CommAlgCat.of F F) p = γH)
    (hp' : affinePointsTarget _ i' (CommAlgCat.of F F) p' = γH')
    (hc : CentralizerLeImage F K i γH) (hc' : CentralizerLeImage F K i' γH')
    (h : affinePoints H (CommAlgCat.of F K))
    (hh : GaloisPoint.extend F K H γH' = h * GaloisPoint.extend F K H γH * h⁻¹) :
    ∃ j : T.toGrp ⟶ H, affinePointsTarget _ j (CommAlgCat.of F F) p = γH' ∧
      ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
        h * affinePointsTarget _ i (CommAlgCat.of F K) t * h⁻¹ := by
  have he : affinePointsTarget _ i (CommAlgCat.of F K) (GaloisPoint.extend F K _ p) =
      GaloisPoint.extend F K H γH := by
    rw [LocalQuotientSurjectivity.affinePointsTarget_extend, hp]
  have he' : affinePointsTarget _ i' (CommAlgCat.of F K) (GaloisPoint.extend F K _ p') =
      GaloisPoint.extend F K H γH' := by
    rw [LocalQuotientSurjectivity.affinePointsTarget_extend, hp']
  obtain ⟨φ, hφ⟩ := exists_torusIso_of_centralizer i hi i' hi' γH 1 h p p'
    (by rw [he, one_mul, inv_one, mul_one]) (he'.trans hh).symm
    (by rw [he]; exact hc) (by rw [he']; exact hc')
  let j := CommGroupScheme.groupHom φ.hom ≫ i'
  have hj (t : affinePoints T.toGrp (CommAlgCat.of F K)) :
      affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ i (CommAlgCat.of F K) t * h⁻¹ := by
    rw [show j = CommGroupScheme.groupHom φ.hom ≫ i' from rfl, affinePointsTarget_apply,
      Grp.comp_hom_hom, ← Category.assoc, ← affinePointsTarget_apply, ← affinePointsTarget_apply,
      hφ, inv_one, mul_one]
  refine ⟨j, ?_, hj⟩
  apply GaloisPoint.extend_injective F K H
  rw [← LocalQuotientSurjectivity.affinePointsTarget_extend, hj, he, hh]

omit [IsSepClosure F K] in
/-- A conjugated torus inclusion uses the same isomorphism from the pinned torus,
with its conjugator multiplied on the left by `h`. -/
theorem move_conjugator {d : GaloisPinningData F K H} {i j : T.toGrp ⟶ H}
    {h : affinePoints H (CommAlgCat.of F K)}
    (hj : ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ i (CommAlgCat.of F K) t * h⁻¹)
    {y : affinePoints H (CommAlgCat.of F K)}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (he : IsConjugatingIso d i y e) : IsConjugatingIso d j (h * y) e := by
  intro t
  rw [basePoints_groupHom_comp, hj, ← basePoints_groupHom_comp, he]
  group

/-- Conjugating the inclusion preserves the roots as characters of the same torus. -/
theorem root_sets {i j : T.toGrp ⟶ H} (hi : IsMaximalTorus i)
    {h : affinePoints H (CommAlgCat.of F K)}
    (hj : ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ i (CommAlgCat.of F K) t * h⁻¹) :
    rootSet K j = rootSet K i := by
  let φ := Iso.refl T
  have hm := baseChange_innerIso_eq_of_points hi.1 i j φ.hom h (by
    intro t
    change affinePointsTarget _ j _ (t ≫ 𝟙 _) = _
    rw [Category.comp_id, hj])
  ext α
  have he := mem_rootSet_of_transport φ _ hm α
  simpa only [φ, splitCharactersCongr_apply, Iso.refl_inv, CategoryTheory.Functor.map_id,
    Category.id_comp] using he

end Stable

section Choice

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : Generic.MatrixLGroup W}
  {D : StandardEndoscopicDatum L} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+
    cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n} {s₀ sH : W → ComplexGL L.untwisted.n}
  {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
  {c : QuasiSplitChoice F K L.untwisted G H}

/-- The point change of `IsQuasiSplitChoice.of_conj`, using smooth factorization over
    the separable closure for the lift to the simply connected group. -/
private theorem change_point {γG' : affinePoints G (CommAlgCat.of F F)}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hcent : CentralizerLeTorus F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.image)
    (x : affinePoints G (CommAlgCat.of F K))
    (hx : x * GaloisPoint.extend F K G γG' * x⁻¹ = GaloisPoint.extend F K G γG) :
    IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG' c := by
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  refine { hc with deltaIIIOne := ?_ }
  obtain ⟨-, -, κ, ⟨-, -, ⟨h₀, hconj₀, -⟩, -⟩, hκ, -⟩ := hc.deltaIIIOne
  obtain ⟨h₁, t₁, hdec⟩ := factor
    a
    (coverPoints F K a h₀ * x)⁻¹
  have e : coverPoints F K a h₁⁻¹ =
      torusPoints F K a t₁ *
        (coverPoints F K a h₀ * x) := by
    calc coverPoints F K a h₁⁻¹
        = torusPoints F K a t₁ *
            (coverPoints F K a h₁ *
              torusPoints F K a t₁)⁻¹ := by
          rw [map_inv]
          group
      _ = _ := by rw [← hdec, inv_inv]
  have hconj : coverPoints F K a h₁⁻¹ *
      GaloisPoint.extend F K G γG' *
      (coverPoints F K a h₁⁻¹)⁻¹ =
      torusPoints F K a
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    rw [e]
    calc _ = torusPoints F K a t₁ *
          (coverPoints F K a h₀ *
            (x * GaloisPoint.extend F K G γG' * x⁻¹) *
            (coverPoints F K a h₀)⁻¹) *
          (torusPoints F K a t₁)⁻¹ := by group
      _ = _ := by
        rw [hx, hconj₀, ← map_inv, ← map_mul, ← map_mul, mul_comm t₁, mul_inv_cancel_right]
  have hγ : ∀ σ : K ≃ₐ[F] K,
      σ • GaloisPoint.extend F K G γG' = GaloisPoint.extend F K G γG' :=
    fun σ => GaloisPoint.conjugate_extend F K G σ γG'
  have hτ : ∀ σ : K ≃ₐ[F] K,
      σ • torusPoints F K a
        (GaloisPoint.extend F K c.torus.toGrp c.image) =
      torusPoints F K a
        (GaloisPoint.extend F K c.torus.toGrp c.image) := by
    intro σ
    rw [← extend_imageInG a₀ c]
    exact GaloisPoint.conjugate_extend F K G σ c.imageInG
  have hex : ∀ σ : K ≃ₐ[F] K, ∃ s, scTorusPoints F K a
      s = h₁⁻¹ * (σ • h₁⁻¹)⁻¹ := by
    intro σ
    have hcov : coverPoints F K a (σ • h₁⁻¹) =
        σ • coverPoints F K a h₁⁻¹ := by
      change (_ ≫ h₁⁻¹) ≫ _ = _ ≫ h₁⁻¹ ≫ _
      rw [Category.assoc]
    refine exists_scTorusPoints_eq_mul_inv a γG'
      c.image hcent ?_ hconj
    rw [hcov, ← hγ σ, ← smul_inv', ← smul_mul', ← smul_mul', hconj, hτ σ]
  choose zf hzf using hex
  let z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints a.scTorus.toGrp
        (CommAlgCat.of F K)) :=
    ⟨zf, fun σ τ => by
      apply scTorusPoints_injective F K a
      rw [map_mul, scTorusPoints_smul, hzf, hzf, hzf, smul_mul', smul_inv', mul_smul]
      simp only [smul_inv', inv_inv]
      group⟩
  have hz : IsLocallyConstant z.val := by
    refine IsLocallyConstant.desc _
      (scTorusPoints F K a) ?_
      (scTorusPoints_injective F K a)
    have : (scTorusPoints F K a) ∘ z.val =
        (fun y => h₁⁻¹ * y⁻¹) ∘ (fun σ : K ≃ₐ[F] K => σ • h₁⁻¹) := funext hzf
    rw [this]
    exact (LocalDuality.InnerFormGalois.isLocallyConstant_smul h₁⁻¹).comp _
  have hzf' : ∀ σ : K ≃ₐ[F] K, scTorusPoints F K a
      (z.val σ) = h₁⁻¹ * (σ • h₁⁻¹)⁻¹ := hzf
  have hinv : IsInvariantClass F K a γG' c.image
      (lcClass z hz) := ⟨z, hz, ⟨h₁⁻¹, hconj, hzf'⟩, rfl⟩
  exact exists_isDeltaIIIOneValue F K a γG' c.image
    c.sT _ hinv κ hκ

/-- The ordinary local condition gives a Galois-fixed element of the dual torus
with the same restriction to the dual of `T_sc` as `sT`. -/
theorem fixed_lift
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c) :
    ∃ r : fixedDual (torusAction F K c.torus),
      scRestriction F K (choiceWithTorus a₀ c.inclusion c.isMaximal) r.val =
        scRestriction F K (choiceWithTorus a₀ c.inclusion c.isMaximal) c.sT := by
  obtain ⟨-, -, -, -, -, _, ⟨hsG, hsH, _, _, -, hχH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨z, hz, he⟩ := D.cohomologous
  have hz' := (center L).inv_mem hz
  obtain ⟨t, ht⟩ := hsG.centralizer_le z⁻¹ hz'.1 fun a =>
    ((Subgroup.mem_centralizer_iff.mp hz'.2) _ (hsG.torus_mem a)).symm
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  have ht1 : scRestriction F K a t = 1 := restriction_trivial hd.reductive a c.rootDatum
    hc.rootDatum t (central_coroot (L := L.untwisted) hsG (ht.symm ▸ hz'))
  refine ⟨⟨t * c.sT, fixed_on_dense hd.denseRange c.torus c.isMaximal.1 _ ?_⟩, ?_⟩
  · intro w
    obtain ⟨-, _, _, _, _, -, hχ⟩ := hχH
    obtain ⟨ω, m, ⟨hm, hact⟩, -⟩ := hχ w
    have hmem : (m * sH w, w) ∈ D.group := by
      simpa using D.group.mul_mem (tits_mem (D := D) hsH hm) (hsH.section_mem w)
    apply hsG.injective
    rw [← hact, map_mul, ht, hc.sT]
    simpa only [mul_inv_rev, mul_assoc] using commutes D he hmem
  · change scRestriction F K a t * scRestriction F K a c.sT = _
    rw [ht1]
    exact one_mul (scRestriction F K a c.sT)

/-- Transport the endoscopic root data along equality of root sets, preserving both
existence of a value for `Δ_III₂` and the value chosen by `deltaIIITwo`. -/
theorem reindex
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (S : Finset (splitCharacters F K c.torus))
    (hr : S = rootFinsetFrom K c.inclusion c.inclusionH c.embedding) :
    ∃ (P : RootPairing S ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)))
      (β : P.Base) (xH : S → Multiplicative ℂ →* ComplexGL L.untwisted.n),
      IsRootSubpairing c.rootDatum P ∧ Set.range P.root = ↑S ∧
      (∃ w, IsDeltaIIITwoValue D c.rootDatum c.base P β
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom xH s₀ sH w) ∧
      deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      deltaIIITwo D c.rootDatum c.base P β
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom xH s₀ sH := by
  subst S
  exact ⟨c.rootDatumH, c.baseH, c.rootHomH, hc.rootSubpairing, hc.rootsH, hc.deltaIIITwo, rfl⟩

private theorem move_choice
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {γH' : affinePoints H (CommAlgCat.of F F)} (j : c.torusH.toGrp ⟶ H)
    (hp : affinePointsTarget _ j (CommAlgCat.of F F) c.point = γH')
    {h : affinePoints H (CommAlgCat.of F K)}
    (hj : ∀ t, affinePointsTarget _ j (CommAlgCat.of F K) t =
      h * affinePointsTarget _ c.inclusionH (CommAlgCat.of F K) t * h⁻¹)
    (hr : rootFinsetFrom K c.inclusion j c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding)
    (hf : rootFinset K j = rootFinset K c.inclusionH) (v : AbsoluteValue F ℝ) :
    ∃ b, IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG b ∧
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG b := by
  obtain ⟨P, β, xH, hsub, hroots, hval, hIII⟩ := reindex hc _ hr
  let b := { c with inclusionH := j, rootDatumH := P, baseH := β, rootHomH := xH }
  obtain ⟨x, e, y, f, hx, hy, hxy⟩ := hc.admissible
  refine ⟨b, ?_, ?_⟩
  · refine ⟨hc.rational, ⟨x, e, h * y, f, hx, move_conjugator hj hy, hxy⟩, hp, hc.aDatum,
      hc.chiDatum, hc.chi_weilChi, hc.rootDatum, hsub, hroots, ?_, hc.sT,
      hc.deltaI, hc.deltaIIIOne, hval⟩
    obtain ⟨g, φ, hφ, htor⟩ := hc.dualTorus_eq
    exact ⟨h * g, φ, move_conjugator hj hφ, htor⟩
  · have hII : deltaIIOf K c.inclusion j c.embedding c.aData c.chi c.point =
        deltaIIOf K c.inclusion c.inclusionH c.embedding c.aData c.chi c.point := by
      unfold deltaIIOf
      rw [hr]
    have hIV : deltaIVOf K v c.inclusion j c.embedding c.point =
        deltaIVOf K v c.inclusion c.inclusionH c.embedding c.point := by
      unfold deltaIVOf
      rw [hf]
    unfold deltaZero
    rw [← hII, ← hIV, hIII]
    rfl

private theorem stable_choice
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {γH' : affinePoints H (CommAlgCat.of F F)} {γG' : affinePoints G (CommAlgCat.of F F)}
    {c' : QuasiSplitChoice F K L.untwisted G H}
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    (hreg : IsStronglyRegularPoint F K γG) (hreg' : IsStronglyRegularPoint F K γG')
    (h : affinePoints H (CommAlgCat.of F K))
    (hh : GaloisPoint.extend F K H γH' = h * GaloisPoint.extend F K H γH * h⁻¹)
    (v : AbsoluteValue F ℝ) :
    ∃ b, IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG b ∧
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG b := by
  have : Smooth H.X.hom := hd.reductiveH.smooth
  have hcent := endoscopicCentralizerLeTorus F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH γG c hreg hc
  have hcent' := endoscopicCentralizerLeTorus F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd γH' γG' c' hreg' hc'
  obtain ⟨_, _, y, f, -, hy, -⟩ := hc.admissible
  obtain ⟨_, _, y', f', -, hy', -⟩ := hc'.admissible
  have hi := conjugatingIsoMaximalTorus F K H hd.reductiveH dH c.torusH c.inclusionH y f hy
  have hi' := conjugatingIsoMaximalTorus F K H hd.reductiveH dH c'.torusH c'.inclusionH y' f' hy'
  obtain ⟨j, hp, hj⟩ := reembed hi hi' c.point c'.point hc.point hc'.point hcent hcent' h hh
  have hr := root_sets hi hj
  have hr' : rootFinsetFrom K c.inclusion j c.embedding =
      rootFinsetFrom K c.inclusion c.inclusionH c.embedding := by
    classical
    simp only [rootFinsetFrom, hr]
  have hf : rootFinset K j = rootFinset K c.inclusionH := by
    classical
    exact congrArg (fun S : Set (splitCharacters F K c.torusH) =>
      if h : S.Finite then h.toFinset else ∅) hr
  exact move_choice hc j hp hj hr' hf v

end Choice

end LocalConjugacy

open LocalConjugacy

/-- Langlands–Shelstad 4.1.C for the quasi-split factor of an ordinary local datum. -/
theorem localDeltaZeroConjugacy : LocalDeltaZeroConjugacyStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH v
    hd γH γH' γG γG' c c' hreg hh hg hc hc'
  obtain ⟨h, hh⟩ := hh
  obtain ⟨g, hg⟩ := hg
  have : Smooth G.X.hom := hd.reductive.smooth
  let x := GaloisPoint.extend F K G g
  have hx : x * GaloisPoint.extend F K G γG * x⁻¹ = GaloisPoint.extend F K G γG' := by
    rw [hg, map_mul, map_mul, map_inv]
  have hreg' := IsStronglyRegularPoint.of_conj hreg x hx
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  have hcent := choiceCentralizerLeTorus F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ pair art jH
    s₀ sH hd γH γG c hreg hc
  have hc₁ := change_point hc hcent
    (γG' := γG') x⁻¹ (by rw [← hx]; group)
  obtain ⟨r, hr⟩ := fixed_lift hd hc
  have hIII := rational_value a γG γG' g hg c.image hcent r c.sT hr
    (isDeltaIIIOneValue_deltaIIIOne F K a γG c.image c.sT hc.deltaIIIOne)
    (isDeltaIIIOneValue_deltaIIIOne F K a γG' c.image c.sT hc₁.deltaIIIOne)
  obtain ⟨b, hb, he⟩ := stable_choice hd hc₁ hc' hreg' hreg' h hh v
  refine Eq.trans (b := deltaZero D q a₀ dsc pair s₀ sH v γG' c) ?_ (he.trans
    (deltaZeroIndependence F K W L.untwisted 1 D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH v
      hd γH' γG' b c' hreg' hb hc'))
  unfold deltaZero
  unfold a at hIII
  rw [hIII]

end Langlands.Endoscopy.TransferFactor.Weil
