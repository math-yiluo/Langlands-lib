import Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement
import Langlands.AbelianScheme.NeronModelBaseChangeSpecialization
import Langlands.AbelianScheme.NeronModelSpecialPoints
import Langlands.AbelianScheme.NeronModelExistence
import Langlands.AbelianScheme.SplitSemiabelianTateRankProof
import Langlands.AbelianScheme.AlgClosedPointDivisibility
import Langlands.GroupScheme.QuasiCompactComponentPowers

/-! # Proof of the specialization of divisible torsion through Néron models

This module proves `NeronDivisibleTorsionSpecializationStatement`
(`neronDivisibleTorsionSpecialization`), following Bosch, Lütkebohmert and Raynaud, *Néron
Models*, §7.3 Lemma 2 and Proposition 3 and §7.4 Proposition 3. Its auxiliary results are:

* lifting of torsion points along a field-valued point over the closed point of a strictly
  Henselian local ring (`commRestrictPoints_eq_one_of_torsion`,
  `exists_commRestrictPoints_eq_of_torsion`, `exists_compatible_lifts`);
* divisibility of the rational points of a split semiabelian variety over an algebraically
  closed field (`exists_pow_eq_of_splitSemiabelian`);
* the comparison of special fibres induced by a homomorphism from a base change
  (`fibreComparison`, `commRestrictPoints_fibreComparison`, `exists_identityComponent_hom`);
* a rational point of a smooth quasi-compact group over a field that is killed by a power of
  `ℓ` and divisible by every power of `ℓ` factors through every open subgroup
  (`exists_lift_of_divisible`);
* the comparison of generic fibres of integral points (`pointsMap_eq_of_geometricPointsHom_eq`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace NeronDivisibleTorsionSpecialization

open GroupScheme Langlands.AlgebraicGeometry NeronBaseChange

/-! ### Points over a field-valued point of a strictly Henselian local ring -/

section FieldPoint

variable {R : Type u} [CommRing R] {Ω : Type u} [Field Ω]
  (g : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R))

/-- Sections of a formally unramified morphism locally of finite type over a local ring are
determined by their composite with a field-valued point over the closed point: the diagonal
of such a morphism is an open immersion, and the section `(σ, τ)` into the fibre product meets
its image at the closed point, hence factors through it. -/
theorem eq_of_fieldPoint_comp_eq [IsLocalRing R] (hg : ∀ t, g t = closedPoint R)
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R)) [FormallyUnramified p]
    [LocallyOfFiniteType p] (σ τ : Spec (CommRingCat.of R) ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (hτ : τ ≫ p = 𝟙 _) (h : g ≫ σ = g ≫ τ) : σ = τ := by
  let u : Spec (CommRingCat.of R) ⟶ pullback p p := pullback.lift σ τ (hσ.trans hτ.symm)
  have hgu : g ≫ u = (g ≫ σ) ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · simp [u]
    · simp [u, h]
  let t₀ : Spec (CommRingCat.of Ω) := closedPoint _
  have hmem : u (closedPoint R) ∈ (pullback.diagonal p).opensRange := by
    rw [← hg t₀, ← Scheme.Hom.comp_apply, hgu, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hpre := Scheme.preimage_eq_top_of_closedPoint_mem u hmem
  have hu : Set.range u ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ u ⁻¹ᵁ (pullback.diagonal p).opensRange := hpre ▸ trivial
    exact this
  let l := IsOpenImmersion.lift (pullback.diagonal p) u hu
  have hl : l ≫ pullback.diagonal p = u := IsOpenImmersion.lift_fac _ _ _
  calc σ = u ≫ pullback.fst p p := (pullback.lift_fst _ _ _).symm
    _ = l := by rw [← hl, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    _ = u ≫ pullback.snd p p := by
      rw [← hl, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    _ = τ := pullback.lift_snd _ _ _

/-- Over a strictly Henselian local ring, every field-valued point over the closed point of an
étale scheme is the restriction of a section. -/
theorem exists_section_of_fieldPoint [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    (hg : ∀ t, g t = closedPoint R) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of R)) [Etale p]
    (y : Spec (CommRingCat.of Ω) ⟶ X) (hy : y ≫ p = g) :
    ∃ σ : Spec (CommRingCat.of R) ⟶ X, σ ≫ p = 𝟙 _ ∧ g ≫ σ = y := by
  let t₀ : Spec (CommRingCat.of Ω) := closedPoint _
  let z := y t₀
  have hz : p z = closedPoint R := by
    rw [← hg t₀, ← hy, Scheme.Hom.comp_apply]
  have hs := residueFieldMap_surjective_of_etale p z hz
  let r := p.residueFieldMap z
  have : IsIso r := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨r.hom.injective, hs⟩
  let b : Spec ((Spec (CommRingCat.of R)).residueField (closedPoint R)) ⟶ X :=
    Spec.map (inv r ≫ ((Spec (CommRingCat.of R)).residueFieldCongr hz).hom) ≫
      X.fromSpecResidueField z
  have hb : b ≫ p = (Spec (CommRingCat.of R)).fromSpecResidueField (closedPoint R) := by
    simp only [b, Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [← Spec.map_comp_assoc]
    simp only [r, IsIso.hom_inv_id_assoc]
    exact Scheme.residueFieldCongr_fromSpecResidueField hz
  obtain ⟨σ, hσ, hσb⟩ := CommutativeAlgebra.HenselianSections.exists_section_of_smooth p b hb
  refine ⟨σ, hσ, ?_⟩
  apply eq_of_comp_eq_of_residueFieldMap_surjective p _ _ t₀ _ _ hs
  · let c : Spec ((Spec (CommRingCat.of R)).residueField (closedPoint R)) := closedPoint _
    have hc := Scheme.fromSpecResidueField_apply (X := Spec (CommRingCat.of R)) (closedPoint R) c
    rw [Scheme.Hom.comp_apply, hg, ← hc, ← Scheme.Hom.comp_apply, hσb]
    simp only [b, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, z]
  · rw [Category.assoc, hσ, Category.comp_id, hy]

/-- The field-valued point `g`, as a morphism to the terminal object over `Spec R`. -/
def fieldBase :
    (Over.map g).obj (Over.mk (𝟙 (Spec (CommRingCat.of Ω)))) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of R))) :=
  Over.homMk g (by simp)

lemma commRestrictPoints_apply (H : CommGroupScheme (Spec (CommRingCat.of R)))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X) :
    commRestrictPoints g H x =
      (baseChangePointsEquiv g H.toGrp (Over.mk (𝟙 _))).symm (fieldBase g ≫ x) :=
  rfl

/-- Restriction along a field-valued point over the closed point of a local ring is injective
on `m`-torsion points of a smooth commutative group scheme, when `m` is invertible. -/
theorem commRestrictPoints_eq_one_of_torsion [IsLocalRing R] (hg : ∀ t, g t = closedPoint R)
    (H : CommGroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] {m : ℕ}
    (hm : IsUnit (m : R)) (x : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X) (hx : x ^ m = 1)
    (h1 : commRestrictPoints g H x = 1) : x = 1 := by
  have : Smooth H.toGrp.X.hom := ‹Smooth H.X.hom›
  have : Etale (torsion H.toGrp (m : ℤ)).X.hom :=
    torsion_etale_of_smooth H.toGrp m (NeronModel.isUnit_natCast_globalSections hm)
  have hx' : fieldBase g ≫ x = fieldBase g ≫ 1 := by
    rw [MonObj.comp_one]
    have := congrArg (baseChangePointsEquiv g H.toGrp (Over.mk (𝟙 _))) h1
    rw [commRestrictPoints_apply, MulEquiv.apply_symm_apply, map_one] at this
    exact this
  obtain ⟨σ₁, hσ₁⟩ := (exists_torsion_lift_iff_pow H.toGrp m x).mpr hx
  obtain ⟨σ₂, hσ₂⟩ := (exists_torsion_lift_iff_pow H.toGrp m 1).mpr (one_pow m)
  have hs : fieldBase g ≫ σ₁ = fieldBase g ≫ σ₂ := by
    apply (cancel_mono (torsionι H.toGrp (m : ℤ)).hom.hom).mp
    rw [Category.assoc, Category.assoc, hσ₁, hσ₂, hx']
  have hσ : σ₁ = σ₂ := by
    apply Over.OverMorphism.ext
    apply eq_of_fieldPoint_comp_eq g hg (torsion H.toGrp (m : ℤ)).X.hom
    · simp
    · simp
    · simpa [fieldBase] using congrArg CommaMorphism.left hs
  rw [← hσ₁, ← hσ₂, hσ]

/-- Over a strictly Henselian local ring, every `m`-torsion point of the fibre of a smooth
commutative group scheme at a field-valued point over the closed point lifts to an `m`-torsion
section, when `m` is invertible. -/
theorem exists_commRestrictPoints_eq_of_torsion [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] (hg : ∀ t, g t = closedPoint R)
    (H : CommGroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] {m : ℕ}
    (hm : IsUnit (m : R))
    (y : Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶ ((CommGroupScheme.baseChange g).obj H).X)
    (hy : y ^ m = 1) :
    ∃ x : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X,
      x ^ m = 1 ∧ commRestrictPoints g H x = y := by
  have : Smooth H.toGrp.X.hom := ‹Smooth H.X.hom›
  have : Etale (torsion H.toGrp (m : ℤ)).X.hom :=
    torsion_etale_of_smooth H.toGrp m (NeronModel.isUnit_natCast_globalSections hm)
  let e := baseChangePointsEquiv g H.toGrp (Over.mk (𝟙 _))
  have hy' : e y ^ m = 1 := by rw [← map_pow, hy, map_one]
  obtain ⟨τ, hτ⟩ := (exists_torsion_lift_iff_pow H.toGrp m (e y)).mpr hy'
  have hτw : τ.left ≫ (torsion H.toGrp (m : ℤ)).X.hom = g := by
    simp
  obtain ⟨σ, hσ, hστ⟩ :=
    exists_section_of_fieldPoint g hg (torsion H.toGrp (m : ℤ)).X.hom τ.left hτw
  let σ' : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ (torsion H.toGrp (m : ℤ)).X :=
    Over.homMk σ (by simpa using hσ)
  refine ⟨σ' ≫ (torsionι H.toGrp (m : ℤ)).hom.hom,
    (exists_torsion_lift_iff_pow H.toGrp m _).mp ⟨σ', rfl⟩, ?_⟩
  have hb : fieldBase g ≫ σ' = τ := by
    apply Over.OverMorphism.ext
    simp [σ', fieldBase, hστ]
  rw [commRestrictPoints_apply, ← Category.assoc, hb, hτ]
  exact e.symm_apply_apply y

end FieldPoint

/-! ### Divisibility of the points of a split semiabelian variety -/

/-- Over an algebraically closed field `k`, the `k`-points of an extension of an abelian variety
by a split torus are divisible by every `n` nonzero in `k`. -/
theorem exists_pow_eq_of_splitSemiabelian {k : Type u} [Field k] [IsAlgClosed k]
    {G : CommGroupScheme (Spec (CommRingCat.of k))} (P : SplitSemiabelianPresentation G)
    {n : ℕ} (hn : (n : k) ≠ 0) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X, y ^ n = x := by
  let q := SplitSemiabelianTateRank.quotientHom P
  let ιq := kernelι q
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  let φq := postcompPoints (Over.mk (𝟙 (Spec (CommRingCat.of k)))) q
  let φι := postcompPoints (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ιq
  obtain ⟨c, hc⟩ := algClosedPointDivisibility _ P.quotient k (𝟙 _) n hn (φq x)
  have : Smooth q.hom.hom.left := P.smooth
  have : Surjective q.hom.hom.left := P.surjective
  obtain ⟨a, ha⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective q.hom.hom.left c.left
  have hw : a ≫ G.X.hom = (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := by
    rw [← Over.w q.hom.hom, ← Category.assoc, ha, Over.w c]
  let h₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X := Over.homMk a hw
  have hh₀ : φq h₀ = c := Over.OverMorphism.ext ha
  have hq : φq (x * (h₀ ^ n)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hh₀, hc, mul_inv_cancel]
  let t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (GroupScheme.kernel q).X :=
    (kernelPointsEquiv q (Over.mk (𝟙 _))).symm ⟨_, hq⟩
  have ht : φι t = x * (h₀ ^ n)⁻¹ :=
    congrArg Subtype.val ((kernelPointsEquiv q (Over.mk (𝟙 _))).apply_symm_apply ⟨_, hq⟩)
  obtain ⟨s, hs⟩ := SplitSemiabelianTateRank.kernel_pow_surjective P hn0 t
  refine ⟨h₀ * φι s, ?_⟩
  rw [mul_pow, ← map_pow, hs, ht, mul_left_comm, mul_inv_cancel, mul_one]

/-- In a monoid in which every element has an `ℓ`-th root, every element is the start of a
sequence of successive `ℓ`-th roots. -/
theorem exists_root_sequence {M : Type*} [Monoid M] (ℓ : ℕ) (hdiv : ∀ g : M, ∃ h, h ^ ℓ = g)
    (x : M) : ∃ xs : ℕ → M, xs 0 = x ∧ ∀ r, xs (r + 1) ^ ℓ = xs r := by
  choose root hroot using hdiv
  refine ⟨fun r => root^[r] x, rfl, fun r => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hroot _

/-- An equation of composites of homomorphisms of commutative group schemes, as an equation of
underlying morphisms over the base. -/
lemma comp_hom_eq_of_comp_eq {S : Scheme.{u}} {G H K M : CommGroupScheme S} {f : G ⟶ H}
    {g : H ⟶ M} {f' : G ⟶ K} {g' : K ⟶ M} (h : f ≫ g = f' ≫ g') :
    (CommGroupScheme.groupHom f).hom.hom ≫ (CommGroupScheme.groupHom g).hom.hom =
      (CommGroupScheme.groupHom f').hom.hom ≫ (CommGroupScheme.groupHom g').hom.hom :=
  congrArg (fun φ => (CommGroupScheme.groupHom φ).hom.hom) h

/-- A homomorphism of commutative group schemes restricts to relative identity components, in
the form of an equation of underlying morphisms over the base. -/
lemma exists_comp_eq_hom {S : Scheme.{u}} {G G' H H' : CommGroupScheme S} {i : H ⟶ G}
    {i' : H' ⟶ G'} (hi : IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom i))
    (hi' : IsRelativeIdentityComponent G'.toGrp (CommGroupScheme.groupHom i')) (F : G ⟶ G') :
    ∃ φ : H ⟶ H', (CommGroupScheme.groupHom φ).hom.hom ≫ (CommGroupScheme.groupHom i').hom.hom =
      (CommGroupScheme.groupHom i).hom.hom ≫ (CommGroupScheme.groupHom F).hom.hom := by
  obtain ⟨φ, hφ⟩ := hi.exists_comp_eq hi' (CommGroupScheme.groupHom F)
  exact ⟨Additive.ofMul φ, congrArg (fun ψ => ψ.hom.hom) hφ⟩

/-! ### The comparison of special fibres -/

section Comparison

variable {S S' T : Scheme.{u}}

/-- The comparison of special fibres along `g = c ≫ β` induced by a homomorphism `F` from the
pullback of `G` along `β` to `H`. -/
def fibreComparison (β : S' ⟶ S) {G : CommGroupScheme S} {H : CommGroupScheme S'}
    (F : (CommGroupScheme.baseChange β).obj G ⟶ H) {g : T ⟶ S} (c : T ⟶ S')
    (hg : g = c ≫ β) :
    (CommGroupScheme.baseChange g).obj G ⟶ (CommGroupScheme.baseChange c).obj H :=
  (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
    (GeometricSemiabelianDescent.commBaseChangeCompIso β c G).hom ≫
    (CommGroupScheme.baseChange c).map F

/-- Restricting a section along `g` and applying the comparison is restricting along `c` the
section `pointsMap β F x`. -/
lemma commRestrictPoints_fibreComparison (β : S' ⟶ S) {G : CommGroupScheme S}
    {H : CommGroupScheme S'} (F : (CommGroupScheme.baseChange β).obj G ⟶ H)
    {g : T ⟶ S} (c : T ⟶ S') (hg : g = c ≫ β) (x : Over.mk (𝟙 S) ⟶ G.X) :
    commRestrictPoints g G x ≫ (CommGroupScheme.groupHom (fibreComparison β F c hg)).hom.hom =
      commRestrictPoints c H (pointsMap β F x) := by
  have hx : (commRestrictPoints g G x).left ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso β c G).hom ≫
      pullback.fst ((CommGroupScheme.baseChange β).obj G).X.hom c =
        c ≫ (commRestrictPoints β G x).left := by
    refine pullback.hom_ext (f := G.X.hom) (g := β) ?_ ?_
    · simp only [Category.assoc, commBaseChange_obj_hom,
        commBaseChangeCompIso_hom_fst_fst β c G, commBaseChangeEqIso_hom_fst hg G,
        commRestrictPoints_left_fst]
      rw [hg, Category.assoc]
    · have h : pullback.fst ((CommGroupScheme.baseChange β).obj G).X.hom c ≫
          pullback.snd G.X.hom β =
          pullback.snd ((CommGroupScheme.baseChange β).obj G).X.hom c ≫ c :=
        pullback.condition
      simp only [Category.assoc, commRestrictPoints_left_snd, Category.comp_id]
      rw [h]
      simp only [commBaseChangeCompIso_hom_snd'_assoc β c G,
        commBaseChangeEqIso_hom_snd_assoc hg G, commRestrictPoints_left_snd_assoc]
      exact Category.id_comp _
  apply Over.OverMorphism.ext
  change (commRestrictPoints g G x).left ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeEqIso hg G).hom ≫
      CommGroupScheme.hom (GeometricSemiabelianDescent.commBaseChangeCompIso β c G).hom ≫
      CommGroupScheme.hom ((CommGroupScheme.baseChange c).map F) = _
  refine pullback.hom_ext (f := H.X.hom) (g := c) ?_ ?_
  · rw [commRestrictPoints_left_fst, pointsMap_left]
    simp only [Category.assoc, commBaseChange_map_fst c F]
    rw [reassoc_of% hx]
  · have hc : CommGroupScheme.hom (fibreComparison β F c hg) ≫
        pullback.snd H.X.hom c = pullback.snd G.X.hom g :=
      hom_comp_structure _
    rw [commRestrictPoints_left_snd]
    change (commRestrictPoints g G x).left ≫ CommGroupScheme.hom (fibreComparison β F c hg) ≫
      pullback.snd H.X.hom c = 𝟙 T
    rw [hc]
    exact commRestrictPoints_left_snd g G x

/-- **Assembly.** Let `ψ` be compatible, through the open immersions `j` and `j'`, with the
comparison of `F` along `g = c ≫ β`, and let `ε₀` be the restriction of the fibre of `ε` along
`c`. If the restriction along `g` of the section `p` is `j(y)`, the restriction along `c` of the
section `xt` is `j'(x)`, and `F(p_{S'}) = ε(xt)`, then `ψ(y) = ε₀(x)`. -/
lemma comp_groupHom_eq_of_pointsMap_eq (β : S' ⟶ S) {N : CommGroupScheme S}
    {N' : CommGroupScheme S'} (F : (CommGroupScheme.baseChange β).obj N ⟶ N') {g : T ⟶ S}
    (c : T ⟶ S') (hg : g = c ≫ β) {G G' : CommGroupScheme T}
    {j : G ⟶ (CommGroupScheme.baseChange g).obj N}
    {j' : G' ⟶ (CommGroupScheme.baseChange c).obj N'}
    (hj' : IsOpenImmersion (CommGroupScheme.groupHom j').hom.hom.left) {ψ : G ⟶ G'}
    (hψ : (CommGroupScheme.groupHom ψ).hom.hom ≫ (CommGroupScheme.groupHom j').hom.hom =
      (CommGroupScheme.groupHom j).hom.hom ≫
        (CommGroupScheme.groupHom (fibreComparison β F c hg)).hom.hom)
    {ε : N' ⟶ N'} {ε₀ : G' ⟶ G'} (hε₀ : ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange c).map ε)
    (p : Over.mk (𝟙 S) ⟶ N.X) (xt : Over.mk (𝟙 S') ⟶ N'.X) (x : Over.mk (𝟙 T) ⟶ G'.X)
    (y : Over.mk (𝟙 T) ⟶ G.X) (hy : y ≫ (CommGroupScheme.groupHom j).hom.hom =
      commRestrictPoints g N p)
    (hxt : commRestrictPoints c N' xt = x ≫ (CommGroupScheme.groupHom j').hom.hom)
    (hF : pointsMap β F p = xt ≫ (CommGroupScheme.groupHom ε).hom.hom) :
    y ≫ (CommGroupScheme.groupHom ψ).hom.hom = x ≫ (CommGroupScheme.groupHom ε₀).hom.hom := by
  have : Mono (CommGroupScheme.groupHom j').hom.hom := Over.mono_of_mono_left _
  have hε₀' := comp_hom_eq_of_comp_eq hε₀
  apply (cancel_mono (CommGroupScheme.groupHom j').hom.hom).mp
  rw [Category.assoc, Category.assoc, hψ, reassoc_of% hy,
    commRestrictPoints_fibreComparison β F c hg p, hF, hε₀', ← Category.assoc, ← hxt]
  have h := congrArg (fun φ => φ xt) (postcompPoints_baseChange_comp_commRestrictPoints c ε)
  simp only [MonoidHom.comp_apply, postcompPoints_apply] at h
  exact h.symm

/-- The homomorphism `ψ` of relative identity components induced by the comparison of `F` along
`g = c ≫ β`, with its effect on points: if the restriction along `g` of the section `p` is
`j(y)`, the restriction along `c` of the section `xt` is `j'(x)`, and `F(p_{S'}) = ε(xt)`, then
`ψ(y) = ε₀(x)`. -/
theorem exists_identityComponent_hom (β : S' ⟶ S) {N : CommGroupScheme S}
    {N' : CommGroupScheme S'} (F : (CommGroupScheme.baseChange β).obj N ⟶ N') {g : T ⟶ S}
    (c : T ⟶ S') (hg : g = c ≫ β) {G G' : CommGroupScheme T}
    {j : G ⟶ (CommGroupScheme.baseChange g).obj N}
    {j' : G' ⟶ (CommGroupScheme.baseChange c).obj N'}
    (hj : IsRelativeIdentityComponent ((CommGroupScheme.baseChange g).obj N).toGrp
      (CommGroupScheme.groupHom j))
    (hj' : IsRelativeIdentityComponent ((CommGroupScheme.baseChange c).obj N').toGrp
      (CommGroupScheme.groupHom j')) :
    ∃ ψ : G ⟶ G', ∀ {ε : N' ⟶ N'} {ε₀ : G' ⟶ G'},
      ε₀ ≫ j' = j' ≫ (CommGroupScheme.baseChange c).map ε →
      ∀ (p : Over.mk (𝟙 S) ⟶ N.X) (xt : Over.mk (𝟙 S') ⟶ N'.X) (x : Over.mk (𝟙 T) ⟶ G'.X)
        (y : Over.mk (𝟙 T) ⟶ G.X),
        y ≫ (CommGroupScheme.groupHom j).hom.hom = commRestrictPoints g N p →
        commRestrictPoints c N' xt = x ≫ (CommGroupScheme.groupHom j').hom.hom →
        pointsMap β F p = xt ≫ (CommGroupScheme.groupHom ε).hom.hom →
        y ≫ (CommGroupScheme.groupHom ψ).hom.hom = x ≫ (CommGroupScheme.groupHom ε₀).hom.hom := by
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_hom hj hj' (fibreComparison β F c hg)
  exact ⟨ψ, fun hε₀ p xt x y hy hxt hF =>
    comp_groupHom_eq_of_pointsMap_eq β F c hg hj'.isOpenImmersion hψ hε₀ p xt x y hy hxt hF⟩

end Comparison

/-! ### Points through the residue field -/

/-- A field-valued point of `Spec R` through the residue field of a local ring `R` lies over the
closed point. -/
lemma residueFieldPoint_apply {R : Type u} [CommRing R] [IsLocalRing R] {Ω : Type u} [Field Ω]
    (τ : ResidueField R →+* Ω) (t : Spec (CommRingCat.of Ω)) :
    (Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap R (ResidueField R)) t = closedPoint R := by
  have h1 : Spec.map (CommRingCat.ofHom τ) t = closedPoint (ResidueField R) :=
    Subsingleton.elim (α := PrimeSpectrum (ResidueField R)) _ _
  have : IsLocalHom
      (CommRingCat.Hom.hom (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  exact (Scheme.Hom.comp_apply _ _ t).trans ((congrArg _ h1).trans Spec_closedPoint)

/-- For a local homomorphism `W → W'` and an embedding `τ` over `k = ResidueField W` of the
residue field of `W'` into `k̄`, the geometric special point of `W` factors through the point
of `Spec W'` defined by `τ`. -/
lemma geometricSpecialPoint_eq_comp {W W' : Type u} [CommRing W] [IsLocalRing W] [CommRing W']
    [IsLocalRing W'] [Algebra W W'] [IsLocalHom (algebraMap W W')]
    (τ : ResidueField W' →+* AlgebraicClosure (ResidueField W))
    (hτ : τ.comp (ResidueField.map (algebraMap W W')) =
      algebraMap (ResidueField W) (AlgebraicClosure (ResidueField W))) :
    geometricSpecialPoint W = (Spec.map (CommRingCat.ofHom τ) ≫
      Spec.algebraMap W' (ResidueField W')) ≫ Spec.algebraMap W W' := by
  simp only [geometricSpecialPoint, Spec.algebraMap, ← Spec.map_comp]
  congr 1
  ext w
  have h := congrArg (fun φ => φ (IsLocalRing.residue W w)) hτ
  simp only [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue] at h
  simpa [IsLocalRing.ResidueField.algebraMap_eq] using h.symm

/-! ### Lifting compatible systems of roots -/

/-- Over a strictly Henselian local ring `R` in which `ℓ` is invertible, let `xs` be a sequence
of successive `ℓ`-th roots of an `ℓ^m`-torsion point `xs 0` of the fibre at a field-valued point
over the closed point. Then there is a sequence of sections `xt` with `xt (r + 1) ^ ℓ = xt r`
whose zeroth term is an `ℓ^m`-torsion section restricting to `xs 0`. -/
theorem exists_compatible_lifts {R : Type u} [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] {Ω : Type u} [Field Ω]
    (g : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R)) (hg : ∀ t, g t = closedPoint R)
    (H : CommGroupScheme (Spec (CommRingCat.of R))) [Smooth H.X.hom] {ℓ : ℕ}
    (hℓ : IsUnit (ℓ : R)) (m : ℕ)
    (xs : ℕ → (Over.mk (𝟙 (Spec (CommRingCat.of Ω))) ⟶ ((CommGroupScheme.baseChange g).obj H).X))
    (h0 : xs 0 ^ (ℓ ^ m) = 1) (hs : ∀ r, xs (r + 1) ^ ℓ = xs r) :
    ∃ xt : ℕ → (Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X),
      xt 0 ^ (ℓ ^ m) = 1 ∧ (∀ r, xt (r + 1) ^ ℓ = xt r) ∧
        commRestrictPoints g H (xt 0) = xs 0 := by
  have hℓpow : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : R) := fun n => by
    rw [Nat.cast_pow]
    exact hℓ.pow n
  have hxs_tors : ∀ r, xs r ^ (ℓ ^ (m + r)) = 1 := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih => rw [← Nat.add_assoc, pow_succ', pow_mul, hs, ih]
  have hlift : ∀ r, ∃ xt : Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ H.X,
      xt ^ (ℓ ^ (m + r)) = 1 ∧ commRestrictPoints g H xt = xs r :=
    fun r => exists_commRestrictPoints_eq_of_torsion g hg H (hℓpow (m + r)) _ (hxs_tors r)
  choose xt hxt_tors hxt_red using hlift
  refine ⟨xt, by simpa using hxt_tors 0, fun r => ?_, hxt_red 0⟩
  have h1 : (xt (r + 1) ^ ℓ) ^ (ℓ ^ (m + r)) = 1 := by
    rw [← pow_mul, ← pow_succ', Nat.add_assoc]
    exact hxt_tors (r + 1)
  have h2 : commRestrictPoints g H (xt (r + 1) ^ ℓ * (xt r)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hxt_red, hxt_red, hs, mul_inv_cancel]
  have h3 : (xt (r + 1) ^ ℓ * (xt r)⁻¹) ^ (ℓ ^ (m + r)) = 1 := by
    rw [mul_pow, inv_pow, h1, hxt_tors, inv_one, one_mul]
  exact mul_inv_eq_one.mp
    (commRestrictPoints_eq_one_of_torsion g hg H (hℓpow (m + r)) _ h3 h2)

/-! ### Divisible torsion points lie in an open subgroup -/

/-- In a smooth quasi-compact group scheme over a field, a rational point killed by a power of
the prime `ℓ` and divisible by every power of `ℓ` factors through every open subgroup: its class
in the finite component group is `ℓ`-power torsion and `ℓ`-divisible. -/
theorem exists_lift_of_divisible {K : Type u} [Field K] (H : GroupScheme (Spec (CommRingCat.of K)))
    [Smooth H.X.hom] [QuasiCompact H.X.hom] {G : GroupScheme (Spec (CommRingCat.of K))}
    (j : G ⟶ H) [IsOpenImmersion j.hom.hom.left] {ℓ : ℕ} (hℓ : ℓ.Prime) (m : ℕ)
    (z : ℕ → (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ H.X)) (h0 : z 0 ^ (ℓ ^ m) = 1)
    (hz : ∀ r, z r ^ (ℓ ^ r) = z 0) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X, y ≫ j.hom.hom = z 0 := by
  obtain ⟨e₀, he₀, hlift0⟩ := IdentityComponent.exists_pos_pow_lift_of_isOpenImmersion H j
  obtain ⟨d, e', hnd, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd he₀.ne' ℓ hℓ.one_lt.ne'
  obtain ⟨y₁, hy₁⟩ := hlift0 (z d)
  have hz1 : z 0 ^ e' = y₁ ≫ j.hom.hom := by
    rw [hy₁, he, pow_mul, hz]
  have hcop : e'.Coprime (orderOf (z 0)) := by
    have hℓe : e'.Coprime ℓ := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnd)
    exact Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one h0)
      (Nat.Coprime.pow_right m hℓe)
  obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hcop
  exact ⟨y₁ ^ n, by rw [MonObj.pow_comp, ← hz1, hn]⟩

/-! ### The generic comparison -/

section Generic

variable {W L : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field L] [Algebra W L] [IsFractionRing W L]
  {W' L' : Type u} [CommRing W'] [IsDomain W'] [IsDiscreteValuationRing W']
  [Field L'] [Algebra W' L'] [IsFractionRing W' L'] [Algebra L L'] [Algebra W W']
  [Algebra W L'] [IsScalarTower W W' L'] [IsScalarTower W L L']

variable (L L') in
/-- The isomorphism, in `Over (Spec L)`, from `Spec L'` with structure morphism
`s : Spec L' ⟶ Spec L` to the terminal object of `Over (Spec L')` viewed over `Spec L` by
postcomposition with `s` (`Over.map s`). Its underlying morphism is the identity of
`Spec L'`. -/
def restrictBase : Over.mk (Spec.algebraMap L L') ⟶
    (Over.map (Spec.algebraMap L L')).obj (Over.mk (𝟙 (Spec (CommRingCat.of L')))) :=
  Over.homMk (𝟙 _) (by simp)

omit [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W L] in
instance : IsIso (restrictBase L L') :=
  ⟨⟨Over.homMk (𝟙 _) (by simp), by ext; simp [restrictBase], by ext; simp [restrictBase]⟩⟩

variable {A J : AbelianScheme (Spec (CommRingCat.of L))} {f : J ⟶ A} {i : A ⟶ J}
  {N : NeronModel W L A} {N₁ : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj A)}
  {N' : NeronModel W' L' ((baseChange (Spec.algebraMap L L')).obj J)}

omit [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W L] in
variable (f N') in
/-- Integral points of `N'` restricted to `Spec L'`, read as points of `J` over
`Spec L' ⟶ Spec L`, followed by `f`. -/
def genericRestrictHom :
    (Over.mk (𝟙 (Spec (CommRingCat.of W'))) ⟶ N'.group.X) →*
      (Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X) :=
  (precompPoints (restrictBase L L') A.toGrp).comp
    ((postcompPoints _ (AbelianScheme.groupHom f)).comp
      ((baseChangePointsEquiv (Spec.algebraMap L L') J.toGrp (Over.mk (𝟙 _))).toMonoidHom.comp
        N'.genericPointsHom))

omit [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W L] in
lemma genericRestrictHom_apply (xt : Over.mk (𝟙 (Spec (CommRingCat.of W'))) ⟶ N'.group.X) :
    genericRestrictHom f N' xt =
      restrictBase L L' ≫ baseChangePointsEquiv (Spec.algebraMap L L') J.toGrp (Over.mk (𝟙 _))
        (N'.genericPointsHom xt) ≫ (AbelianScheme.groupHom f).hom.hom :=
  rfl

/-- Postcomposition with the base change of a homomorphism of abelian varieties commutes with
`baseChangePointsEquiv`. -/
lemma baseChangePointsEquiv_baseChange_map {B B' : AbelianScheme (Spec (CommRingCat.of L))}
    (g : B ⟶ B')
    (z : Over.mk (𝟙 (Spec (CommRingCat.of L'))) ⟶
      ((baseChange (Spec.algebraMap L L')).obj B).toGrp.X) :
    baseChangePointsEquiv (Spec.algebraMap L L') B'.toGrp (Over.mk (𝟙 _))
        (z ≫ (AbelianScheme.groupHom ((baseChange (Spec.algebraMap L L')).map g)).hom.hom) =
      baseChangePointsEquiv (Spec.algebraMap L L') B.toGrp (Over.mk (𝟙 _)) z ≫
        (AbelianScheme.groupHom g).hom.hom :=
  baseChangePointsEquiv_comp (Spec.algebraMap L L') (AbelianScheme.groupHom g) _ z

/-- **Generic comparison.** Let `F₁ : N_{W'} ⟶ N₁` extend the identity of `A_{L'}`, let
`G₁ : N₁ ⟶ N'` extend `i_{L'}` and `ε` extend `(f ≫ i)_{L'}`. If the integral point `p` of `N`
and the integral point `xt` of `N'` satisfy `p_{L'} = f(xt_{L'})` as points of `A` over
`Spec L' ⟶ Spec L`, then `(F₁ ≫ G₁)(p_{W'}) = ε(xt)`. -/
theorem pointsMap_eq_of_geometricPointsHom_eq
    {F₁ : (CommGroupScheme.baseChange (Spec.algebraMap W W')).obj N.group ⟶ N₁.group}
    (hF₁ : (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W' L')).map F₁ =
      (genericBaseChangeIso N N₁).hom)
    {G₁ : N₁.group ⟶ N'.group}
    (hG₁ : AbelianScheme.commHom ((baseChange (Spec.algebraMap L L')).map i) ≫
        N'.genericIso.hom =
      N₁.genericIso.hom ≫
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W' L')).map G₁)
    {ε : N'.group ⟶ N'.group}
    (hε : AbelianScheme.commHom ((baseChange (Spec.algebraMap L L')).map (f ≫ i)) ≫
        N'.genericIso.hom =
      N'.genericIso.hom ≫
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W' L')).map ε)
    (p : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X)
    (xt : Over.mk (𝟙 (Spec (CommRingCat.of W'))) ⟶ N'.group.X)
    (hp : N.geometricPointsHom (Spec.algebraMap L L') p = genericRestrictHom f N' xt) :
    pointsMap (Spec.algebraMap W W') (F₁ ≫ G₁) p = xt ≫ (CommGroupScheme.groupHom ε).hom.hom := by
  apply N'.genericPointsHom_bijective.1
  have h1 := congrArg (fun φ => φ (pointsMap (Spec.algebraMap W W') F₁ p))
    (NeronModel.genericPointsHom_naturality N₁ N' ((baseChange (Spec.algebraMap L L')).map i)
      G₁ hG₁)
  have h2 := congrArg (fun φ => φ xt)
    (NeronModel.genericPointsHom_naturality N' N'
      ((baseChange (Spec.algebraMap L L')).map (f ≫ i)) ε hε)
  simp only [MonoidHom.comp_apply, postcompPoints_apply] at h1 h2
  have hF : pointsMap (Spec.algebraMap W W') (F₁ ≫ G₁) p =
      pointsMap (Spec.algebraMap W W') F₁ p ≫ (CommGroupScheme.groupHom G₁).hom.hom := by
    simp only [NeronBaseChange.pointsMap_apply]
    rfl
  rw [hF, ← h1, ← h2]
  apply (baseChangePointsEquiv (Spec.algebraMap L L') J.toGrp (Over.mk (𝟙 _))).injective
  rw [baseChangePointsEquiv_baseChange_map, baseChangePointsEquiv_baseChange_map]
  apply (cancel_epi (restrictBase L L')).mp
  have hA : restrictBase L L' ≫ baseChangePointsEquiv (Spec.algebraMap L L') A.toGrp
      (Over.mk (𝟙 _)) (N₁.genericPointsHom (pointsMap (Spec.algebraMap W W') F₁ p)) =
        N.geometricPointsHom (Spec.algebraMap L L') p := by
    have h := geometricPointsHom_pointsMap hF₁ (𝟙 (Spec (CommRingCat.of L'))) p
    have h₁ : N₁.geometricPointsHom (𝟙 _) (pointsMap (Spec.algebraMap W W') F₁ p) =
        N₁.genericPointsHom (pointsMap (Spec.algebraMap W W') F₁ p) := by
      rw [NeronModel.geometricPointsHom, MonoidHom.comp_apply, Tate.pointRestriction_apply,
        ← Tate.eq_basePoint _ (𝟙 _), Category.id_comp]
    rw [← h₁, h]
    simp only [NeronModel.geometricPointsHom, MonoidHom.comp_apply,
      Tate.pointRestriction_apply, ← Category.assoc]
    congr 1
  rw [← Category.assoc, hA, hp, genericRestrictHom_apply]
  simp only [Category.assoc]
  rfl

end Generic

end NeronDivisibleTorsionSpecialization

open NeronDivisibleTorsionSpecialization NeronBaseChange GroupScheme in
/-- **Specialization of divisible torsion through Néron models** (Bosch, Lütkebohmert and
Raynaud, *Néron Models*, §7.3 Proposition 3 and §7.4 Proposition 3): proof of
`NeronDivisibleTorsionSpecializationStatement`. -/
theorem neronDivisibleTorsionSpecialization :
    NeronDivisibleTorsionSpecializationStatement.{u} := by
  intro W L _ _ _ _ _ _ A N ℓ _ hℓ J f i L' _ _ W' _ _ _ _ _ _ _ _ _ _ _ _ hrat N' ε hε τ hτ
    G' j' hj' hP' ε₀ hε₀ G j hj
  let β : Spec (CommRingCat.of W') ⟶ Spec (CommRingCat.of W) := Spec.algebraMap W W'
  let s : Spec (CommRingCat.of L') ⟶ Spec (CommRingCat.of L) := Spec.algebraMap L L'
  let c : Spec (CommRingCat.of (AlgebraicClosure (ResidueField W))) ⟶
      Spec (CommRingCat.of W') :=
    Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W' (ResidueField W')
  have hc : ∀ t, c t = closedPoint W' := residueFieldPoint_apply τ
  have hgc : geometricSpecialPoint W = c ≫ β := geometricSpecialPoint_eq_comp τ hτ
  have hℓ' : IsUnit (ℓ : W') := by simpa using hℓ.map (algebraMap W W')
  have hℓk : (ℓ : AlgebraicClosure (ResidueField W)) ≠ 0 :=
    natCast_ne_zero_algebraicClosure hℓ
  have : Smooth N'.group.X.hom := N'.property.smooth
  have : Smooth N.group.X.hom := N.property.smooth
  -- The homomorphism `F : N_{W'} ⟶ N'` extending `i_{L'}`, and `ψ`.
  obtain ⟨N₁⟩ := neronModelExistence W' L' ((baseChange s).obj A)
  obtain ⟨F₁, hF₁⟩ := NeronBaseChange.exists_baseChangeHom N N₁
  obtain ⟨G₁, hG₁⟩ := NeronModel.exists_hom_extension N₁ N' ((baseChange s).map i)
  obtain ⟨ψ, hψ⟩ := exists_identityComponent_hom β (F₁ ≫ G₁) c hgc hj hj'
  refine ⟨ψ, ?_⟩
  intro x m hx
  -- Successive `ℓ`-th roots of `x` and their lifts to `N'(W')`.
  obtain ⟨P'⟩ := hP'
  obtain ⟨xs, hxs0, hxs⟩ :=
    exists_root_sequence ℓ (exists_pow_eq_of_splitSemiabelian P' hℓk) x
  obtain ⟨xt, hxt0, hxt, hxt_red⟩ := exists_compatible_lifts c hc N'.group hℓ' m
    (fun r => xs r ≫ (CommGroupScheme.groupHom j').hom.hom)
    (by rw [← MonObj.pow_comp, hxs0, hx, MonObj.one_comp])
    (fun r => by rw [← MonObj.pow_comp, hxs])
  -- The points `a r = f(x̃_r)` of `A` over `Spec L' ⟶ Spec L`, and their integral points of `N`.
  let a : ℕ → (Over.mk s ⟶ A.toGrp.X) := fun r => genericRestrictHom f N' (xt r)
  have ha0 : a 0 ^ (ℓ ^ m) = 1 := by
    simp only [a]
    rw [← map_pow, hxt0, map_one]
  have ha : ∀ r, a (r + 1) ^ ℓ = a r := fun r => by
    simp only [a]
    rw [← map_pow, hxt r]
  choose b hb using hrat a m ha0 ha
  have hp : ∀ r, ∃ p : Over.mk (𝟙 (Spec (CommRingCat.of W))) ⟶ N.group.X,
      N.geometricPointsHom s p = a r := by
    intro r
    obtain ⟨p, hp⟩ := N.genericPointsHom_bijective.2 (b r)
    refine ⟨p, ?_⟩
    rw [NeronModel.geometricPointsHom, MonoidHom.comp_apply, hp]
    exact hb r
  choose p hpa using hp
  have hp_succ : ∀ r, p (r + 1) ^ ℓ = p r := fun r =>
    N.geometricPointsHom_injective s (by rw [map_pow, hpa, hpa, ha])
  have hp0 : p 0 ^ (ℓ ^ m) = 1 :=
    N.geometricPointsHom_injective s (by rw [map_pow, hpa, map_one, ha0])
  have hp_pow : ∀ r, p r ^ (ℓ ^ r) = p 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', pow_mul, hp_succ, ih]
  -- The reduction of `p 0` lies in the identity component `G`.
  have : Smooth N.geometricSpecialFibre.toGrp.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : QuasiCompact N.group.X.hom := N.property.quasiCompact
  have : QuasiCompact N.geometricSpecialFibre.toGrp.X.hom := by
    change QuasiCompact (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : IsOpenImmersion (CommGroupScheme.groupHom j).hom.hom.left := hj.isOpenImmersion
  obtain ⟨y, hy⟩ := exists_lift_of_divisible N.geometricSpecialFibre.toGrp
    (CommGroupScheme.groupHom j) (Fact.out : ℓ.Prime) m
    (fun r => commRestrictPoints (geometricSpecialPoint W) N.group (p r))
    (by rw [← map_pow, hp0, map_one]) (fun r => by rw [← map_pow, hp_pow])
  -- Comparison of `F (p 0)` with `ε (x̃ 0)`, and conclusion.
  have hG2 : pointsMap β (F₁ ≫ G₁) (p 0) = xt 0 ≫ (CommGroupScheme.groupHom ε).hom.hom :=
    pointsMap_eq_of_geometricPointsHom_eq hF₁ hG₁ hε (p 0) (xt 0) (hpa 0)
  exact ⟨y, hψ hε₀ (p 0) (xt 0) x y hy (by rw [← hxs0]; exact hxt_red) hG2⟩

end Langlands.AbelianScheme
