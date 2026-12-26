import Langlands.Stabilization.Descent.StableSplitting
import Langlands.Stabilization.TwistedElliptic.StableIndexProof
import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof

/-! # Finiteness of local stable splitting via the geometric component group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer TwistedElliptic
open TwistedElliptic.Centralizer QuotientIntegration GroupScheme.GaloisPointComparison
open TwistedConjugacy (boundary)

universe u v

namespace StableSplitting

section Counting

variable (Γ : Type u) [Group Γ] [TopologicalSpace Γ]

private def bounded (n : ℕ) : Set (Subgroup Γ) :=
  {U | IsOpen (U : Set Γ) ∧ U.index ≤ n ∧ Finite (Γ ⧸ U)}

private theorem local_bound (F : Type u) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    (bounded (Gal F) n).Finite := by
  refine ((LocalField.finiteSubextensionsBoundedDegree F n).image
    IntermediateField.fixingSubgroup).subset ?_
  rintro U ⟨ho, hn, -⟩
  have he : (IntermediateField.fixedField U).fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen ho⟩
  refine ⟨IntermediateField.fixedField U, ⟨?_, ?_⟩, he⟩
  · apply (InfiniteGalois.isOpen_iff_finite _).mp
    rw [he]
    exact ho
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, he]
    exact hn

/-- A map whose fibres are permuted by left translations factors injectively
through the cosets of its fibre at one. -/
private theorem finite_maps (Y : Type v) [Finite Y]
    (hΓ : (bounded Γ (Nat.card Y)).Finite) :
    {f : Γ → Y | IsLocallyConstant f ∧
      ∀ a b c : Γ, f a = f b → f (c * a) = f (c * b)}.Finite := by
  let maps (U : Subgroup Γ) := Set.range (fun g : Γ ⧸ U → Y => fun a : Γ => g a)
  have hm : (⋃ U ∈ bounded Γ (Nat.card Y), maps U).Finite := by
    apply hΓ.biUnion
    intro U hU
    have : Finite (Γ ⧸ U) := hU.2.2
    exact Set.finite_range _
  refine hm.subset ?_
  rintro f ⟨hl, hf⟩
  let U : Subgroup Γ :=
    { carrier := {a | f a = f 1}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        exact (hf b 1 a hb).trans (by rw [mul_one]; exact ha)
      inv_mem' := by
        intro a ha
        change f a⁻¹ = f 1
        simpa only [inv_mul_cancel, mul_one] using (hf a 1 a⁻¹ ha).symm }
  have eq (a b : Γ) : a⁻¹ * b ∈ U ↔ f a = f b := by
    change f (a⁻¹ * b) = f 1 ↔ _
    constructor
    · intro h
      simpa only [mul_inv_cancel_left, mul_one] using (hf _ _ a h).symm
    · intro h
      simpa only [inv_mul_cancel] using (hf _ _ a⁻¹ h).symm
  let g : Γ ⧸ U → Y := Quotient.lift f (fun a b h =>
    (eq a b).mp (QuotientGroup.leftRel_apply.mp h))
  have hg : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    exact fun x y h => QuotientGroup.eq.mpr ((eq x y).mpr h)
  have : Finite (Γ ⧸ U) := Finite.of_injective g hg
  apply Set.mem_iUnion₂.mpr
  refine ⟨U, ⟨hl.isOpen_fiber (f 1), ?_, this⟩, g, rfl⟩
  rw [Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective g hg

end Counting

/- The transport arguments specialize the schematic calculations in
`Langlands.Stabilization.TwistedElliptic.StableConjugacyProof` to the neutral component.
The transporter here need only have a rational endpoint. -/
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "B" => Spec (CommRingCat.of F)
local notation "Ω" => Functor.obj (algSpec (CommRingCat.of F))
  (Opposite.op (CommAlgCat.of F (AlgebraicClosure F)))

private theorem geometric_eq (p : rationalPoints G) : geometricPoint p = G.constantPoint p Ω := by
  apply Over.OverMorphism.ext
  change baseMap F (AlgebraicClosure F) ≫ (rationalCoeffEquiv F G p).left =
    baseMap F (AlgebraicClosure F) ≫ p.left
  rw [rationalCoeffEquiv_left]

private theorem reverse_endpoint {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}
    (hx : endpoint θ p x = geometricPoint q) : endpoint θ q x⁻¹ = geometricPoint p := by
  rw [endpoint, ← hx, endpoint, inv_inv, map_inv]
  group

private theorem conjugate_fixed {A : Type*} [Group A] (p q x y t v : A)
    (hx : x⁻¹ * p * y = q) :
    q * v * q⁻¹ = t ↔ p * (y * v * y⁻¹) * p⁻¹ = x * t * x⁻¹ := by
  subst q
  rw [← (MulAut.conj x).injective.eq_iff, MulAut.conj_apply, MulAut.conj_apply]
  group

variable (hG : IsConnectedReductive G) {θ : G ≅ G} {p q : rationalPoints G} {x : Geom G}

private theorem full_iff {U : Over B} (p : rationalPoints G) (θ : G ≅ G) (t : U ⟶ G.X) :
    t ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier U ↔
      G.constantPoint p U * (t ≫ θ.hom.hom.hom) * (G.constantPoint p U)⁻¹ = t := by
  rw [(full hG θ p).represents.2, mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom,
    Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]

private theorem full_transport (hx : endpoint θ p x = geometricPoint q) :
    TransportsSubgroup x (SubgroupFunctor.range (full hG θ q).hom)
      (SubgroupFunctor.range (full hG θ p).hom) := by
  intro U s t
  rw [full_iff, full_iff, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  apply conjugate_fixed
  change x⁻¹ * geometricPoint p * (x ≫ θ.hom.hom.hom) = geometricPoint q at hx
  rw [geometric_eq, geometric_eq] at hx
  have he := congrArg (fun z => s ≫ z) hx
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, constantPoint_naturality] using he

variable [CharZero F]

omit [CharZero F] in
private theorem neutral_lift {H : GroupScheme B} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    {V : Over B} [ConnectedSpace V.left] (y : V ⟶ H.X) (e : Ω ⟶ V) (he : e ≫ y = 1) :
    ∃ d : V ⟶ (identityComponent H).X, d ≫ (identityComponentι H).hom.hom = y := by
  have hr : Set.range y.left ⊆ Set.range (identityComponentι H).hom.hom.left := by
    rw [IdentityComponent.range_identityComponentι]
    apply (isConnected_range y.left.continuous).isPreconnected.subset_connectedComponent
    let a : (Ω).left := IsLocalRing.closedPoint (AlgebraicClosure F)
    refine ⟨e.left a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, CategoryTheory.Hom.one_def,
      Over.comp_left, Scheme.Hom.comp_apply, IdentityComponent.unit_left_apply]
  exact ⟨FiniteEtaleImage.liftOver _ y hr, FiniteEtaleImage.liftOver_fac _ _ _⟩

private theorem neutral_transport (hx : endpoint θ p x = geometricPoint q)
    {U : Over B} (s : U ⟶ Ω) (d : U ⟶ (identityComponent (full hG θ q).group).X) :
    ∃ b : U ⟶ (identityComponent (full hG θ p).group).X,
      b ≫ (identityComponentι (full hG θ p).group ≫ (full hG θ p).hom).hom.hom =
        (s ≫ x) * (d ≫ (identityComponentι (full hG θ q).group ≫ (full hG θ q).hom).hom.hom) *
          (s ≫ x)⁻¹ := by
  let D := identityComponent (full hG θ q).group
  let i := identityComponentι (full hG θ q).group
  let j := (full hG θ q).hom
  -- Conjugate the universal point of the neutral component over the algebraic closure.
  let V := Ω ⊗ D.X
  let a : V ⟶ Ω := fst _ _
  let r : V ⟶ D.X := snd _ _
  have hV : ConnectedSpace V.left := by
    change ConnectedSpace ↥(Limits.pullback (Ω).hom D.X.hom : Scheme.{u})
    have : ConnectedSpace (Ω).left := inferInstanceAs (ConnectedSpace (PrimeSpectrum (AlgebraicClosure F)))
    infer_instance
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp
    ((full_transport hG hx V a (r ≫ (i ≫ j).hom.hom)).mp
      (SubgroupFunctor.mem_range.mpr ⟨r ≫ i.hom.hom, by rw [Category.assoc, Grp.comp_hom_hom]⟩))
  let e : Ω ⟶ V := lift (𝟙 _) 1
  have he : e ≫ y = 1 := by
    apply (full hG θ p).represents.1.right_cancellation
    rw [Category.assoc, hy, MonObj.one_comp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc e r, show e ≫ r = 1 from lift_snd _ _, MonObj.one_comp, mul_one,
      mul_inv_cancel]
  obtain ⟨z, hz⟩ := neutral_lift y e he
  refine ⟨lift s d ≫ z, ?_⟩
  rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc z, hz, hy, MonObj.comp_mul,
    MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc _ a, ← Category.assoc _ r]
  rw [show lift s d ≫ a = s from lift_fst _ _, show lift s d ≫ r = d from lift_snd _ _]

omit [CharZero F] in
private theorem geomFull_iff (θ : G ≅ G) (p : rationalPoints G) (x : Geom G) :
    x ∈ geomFull hG θ p ↔ endpoint θ p x = geometricPoint p := by
  change x ∈ (SubgroupFunctor.range (full hG θ p).hom).carrier Ω ↔
    x⁻¹ * geometricPoint p * (x ≫ θ.hom.hom.hom) = geometricPoint p
  rw [full_iff, ← geometric_eq, mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]

private def neutralGeom (θ : G ≅ G) (p : rationalPoints G) : Subgroup (Geom G) :=
  (SubgroupFunctor.range (identityComponentι (full hG θ p).group ≫
    (full hG θ p).hom)).carrier Ω

private theorem neutral_conj (hx : endpoint θ p x = geometricPoint q) {t : Geom G}
    (ht : t ∈ neutralGeom hG θ q) : x * t * x⁻¹ ∈ neutralGeom hG θ p := by
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp ht
  obtain ⟨b, hb⟩ := neutral_transport hG hx (𝟙 _) d
  rw [Category.id_comp, hd] at hb
  exact SubgroupFunctor.mem_range.mpr ⟨b, hb⟩

private theorem neutral_galois (σ : Gal F) {t : Geom G} (ht : t ∈ neutralGeom hG θ p) :
    σ • t ∈ neutralGeom hG θ p :=
  (SubgroupFunctor.range (identityComponentι (full hG θ p).group ≫
    (full hG θ p).hom)).comp_mem
      ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op) (x := t) ht

open IdentityComponent

omit [CharZero F] in
/-- A section in the identity component after base change is an original
identity-component point with coefficients in the larger field. -/
private theorem neutral_after_extension (C : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (r : rationalPoints (baseChanged F (AlgebraicClosure F) C))
    (hr : r ∈ rationalIdentitySubgroup (baseChanged F (AlgebraicClosure F) C)) :
    baseChangeCoeffEquiv F (AlgebraicClosure F) C r ∈
      (SubgroupFunctor.range (identityComponentι C)).carrier Ω := by
  obtain ⟨y, rfl⟩ := (mem_rationalIdentitySubgroup _ _).mp hr
  let φ := algebraMap F (AlgebraicClosure F)
  let t := y ≫ (baseChangeIso C φ).inv.hom.hom
  have he : rationalPoints.map ((GroupScheme.baseChange (specMap φ)).map
      (identityComponentι C)) t =
      y ≫ (identityComponentι (baseChanged F (AlgebraicClosure F) C)).hom.hom := by
    dsimp only [t]
    rw [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, baseChangeIso_inv_comp]
  refine SubgroupFunctor.mem_range.mpr ⟨baseChangeCoeffEquiv F (AlgebraicClosure F)
    (identityComponent C) t, ?_⟩
  rw [← he]
  exact (baseChangeCoeffEquiv_map F (AlgebraicClosure F) (identityComponentι C) t).symm

/-- Geometric components, realized inside the ambient left coset space. -/
private def components (θ : G ≅ G) (p : rationalPoints G) :
    Set (LeftQuotient (neutralGeom hG θ p)) :=
  {c | ∃ x ∈ geomFull hG θ p, Quotient.mk _ x = c}

/-- Use the rational components after extension to the algebraic closure,
as in `Langlands.Stabilization.TwistedElliptic.StableIndexProof`, without imposing
Galois fixity. -/
private theorem finite_components (θ : G ≅ G) (p : rationalPoints G) :
    Finite (components hG θ p) := by
  let C := (full hG θ p).group
  let D := baseChanged F (AlgebraicClosure F) C
  let e := baseChangeCoeffEquiv F (AlgebraicClosure F) C
  let i := GaloisH1.onPoints (full hG θ p).hom
  have aux (c : components hG θ p) :
      ∃ r : rationalPoints D, Quotient.mk _ (i (e r)) = c.val := by
    obtain ⟨x, ⟨t, ht⟩, hx⟩ := c.property
    obtain ⟨r, rfl⟩ := e.surjective t
    exact ⟨r, (congrArg (Quotient.mk _) ht).trans hx⟩
  choose r hr using aux
  refine Finite.of_injective (fun c => rationalComponentProjection D (r c)) ?_
  intro c b h
  change rationalComponentProjection D (r c) = rationalComponentProjection D (r b) at h
  have h₁ : r b * (r c)⁻¹ ∈ rationalIdentitySubgroup D := by
    rw [← ker_rationalComponentProjection]
    change rationalComponentProjection D (r b * (r c)⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have h₂ := neutral_after_extension C _ h₁
  rw [Subtype.ext_iff, ← hr c, ← hr b, Quotient.eq, QuotientGroup.rightRel_apply]
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul]
  obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp h₂
  refine SubgroupFunctor.mem_range.mpr ⟨u, ?_⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, hu]
  rfl

omit [CharZero F] in
private theorem boundary_full (hx : endpoint θ p x = geometricPoint q) (σ : Gal F) :
    boundary (Gal F) x σ ∈ geomFull hG θ p := by
  have hp : σ • geometricPoint p = geometricPoint p := GaloisPoint.conjugate_extend _ _ _ σ _
  have hq : σ • geometricPoint q = geometricPoint q := GaloisPoint.conjugate_extend _ _ _ σ _
  have hσ : endpoint θ p (σ • x) = geometricPoint q := by
    refine Eq.trans ?_ ((congrArg (fun a => σ • a) hx).trans hq)
    rw [endpoint, endpoint, smul_mul', smul_mul', smul_inv', hp]
    exact congrArg (fun z => (σ • x)⁻¹ * geometricPoint p * z)
      (DFunLike.congr_fun (G.affinePointsTarget_naturality θ.hom (CommAlgCat.ofHom σ.toAlgHom)) x).symm
  apply (geomFull_iff hG θ p _).mpr
  refine Eq.trans ?_ (reverse_endpoint hσ)
  rw [endpoint, endpoint, ← hx, endpoint, boundary, map_mul, map_inv]
  group

private def pattern (hx : endpoint θ p x = geometricPoint q) (σ : Gal F) :
    components hG θ p :=
  ⟨Quotient.mk _ (boundary (Gal F) x σ), _, boundary_full hG hx σ, rfl⟩

private theorem pattern_eq {r : rationalPoints G} {y : Geom G}
    (hx : endpoint θ p x = geometricPoint q) (hy : endpoint θ p y = geometricPoint r)
    (σ τ : Gal F) : pattern hG hx σ = pattern hG hy τ ↔
      boundary (Gal F) y τ * (boundary (Gal F) x σ)⁻¹ ∈ neutralGeom hG θ p := by
  rw [Subtype.ext_iff, pattern, pattern, Quotient.eq, QuotientGroup.rightRel_apply]

private theorem pattern_lc (hx : endpoint θ p x = geometricPoint q) :
    IsLocallyConstant (pattern hG hx) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have lc : IsLocallyConstant (fun σ : Gal F => σ • x) :=
    GaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) G x
  rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
  intro σ
  filter_upwards [lc σ] with τ hτ
  rw [pattern_eq, boundary, boundary, hτ, mul_inv_cancel]
  exact Subgroup.one_mem _

private theorem pattern_translate (hx : endpoint θ p x = geometricPoint q)
    (σ τ ρ : Gal F) (h : pattern hG hx σ = pattern hG hx τ) :
    pattern hG hx (ρ * σ) = pattern hG hx (ρ * τ) := by
  rw [pattern_eq] at h ⊢
  have he := (geomFull_iff hG θ p _).mp (boundary_full hG hx ρ)
  refine Eq.mp (congrArg (fun a => a ∈ neutralGeom hG θ p) ?_)
    (neutral_conj hG he (neutral_galois hG ρ h))
  simp only [boundary, mul_smul, smul_mul', smul_inv']
  group

/-- Equal component values suffice to compare the two endpoints. -/
private theorem same_class {r : rationalPoints G} {y : Geom G}
    (hx : endpoint θ p x = geometricPoint q) (hy : endpoint θ p y = geometricPoint r)
    (h : pattern hG hx = pattern hG hy) : StablyConjugate hG θ q r := by
  refine ⟨x⁻¹ * y, ?_, fun σ => ?_⟩
  · rw [endpoint, ← hx, ← hy, endpoint, endpoint, map_mul, map_inv]
    group
  · have ht := (pattern_eq hG hx hy σ σ).mp (congrFun h σ)
    have ht' := neutral_conj hG (reverse_endpoint hx) ht
    have he : boundary (Gal F) (x⁻¹ * y) σ =
        x⁻¹ * (boundary (Gal F) y σ * (boundary (Gal F) x σ)⁻¹) * (x⁻¹)⁻¹ := by
      simp only [boundary, smul_mul', smul_inv']
      group
    rw [he]
    exact neutral_le_stable hG θ q Ω ht'

private theorem finite_classes (hΓ : ∀ n, (bounded (Gal F) n).Finite)
    (θ : G ≅ G) (p : rationalPoints G) : (stableClassesInOrbit hG θ p).Finite := by
  have : Finite (components hG θ p) := finite_components hG θ p
  let S := stableClassesInOrbit hG θ p
  have reps (O : S) : ∃ (q : rationalPoints G) (x : Geom G),
      endpoint θ p x = geometricPoint q ∧ O.val = {r | StablyConjugate hG θ q r} := O.property
  choose q x hx hq using reps
  let T := {f : Gal F → components hG θ p | IsLocallyConstant f ∧
      ∀ a b c : Gal F, f a = f b → f (c * a) = f (c * b)}
  have : Finite T := (finite_maps (Gal F) (components hG θ p) (hΓ _)).to_subtype
  let f : S → T := fun O => ⟨pattern hG (hx O), pattern_lc hG (hx O),
    pattern_translate hG (hx O)⟩
  change Finite S
  refine Finite.of_injective f ?_
  intro O P he
  have h := same_class hG (hx O) (hx P) (congrArg Subtype.val he)
  have eqv := (stableConjugacy hG θ).1
  apply Subtype.ext
  rw [hq, hq]
  exact Set.ext fun _ => ⟨eqv.trans (eqv.symm h), eqv.trans h⟩

end StableSplitting

open StableSplitting

/-- Local stable splitting of one geometric twisted orbit. -/
theorem stableSplitting : StableSplittingStatement.{u} := by
  constructor
  · intro F _ _ _ G hG θ p
    refine finite_classes hG (fun _ => ?_) θ p
    exact Set.toFinite _
  · intro F _ _ _ _ _ G hG θ p
    exact finite_classes hG (local_bound F) θ p

end Langlands.Stabilization.Descent
