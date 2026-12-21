import Langlands.Endoscopy.Rigid.Global.Cohomology
import Langlands.Endoscopy.Rigid.Global.GeometricLocalization

/-! # Localization of global rigid cocycles and classes

Kaletha, *Global rigid inner forms*, §3.6, (3.19)–(3.20). The isomorphism
`extendBand` allows us to give the localizing map directly into the global
extension. The quotient by central coboundaries keeps track of more information
than the local cohomology set.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois TwistedConjugacy

universe u w w'

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} (v : Place F) (E : PExtension ι)
  (W : UExtension (Completion v) (AlgebraicClosure (Completion v)))

/-- A lift of the local Galois map to the extensions, with the map on kernels
specified by the geometric localization of the bands. -/
structure LocalizingMap where
  map : W.carrier →ₜ* E.carrier
  proj_map : ∀ w, E.proj (map w) = decomp ι v (W.proj w)
  map_incl : ∀ x, map (W.incl x) = E.incl (geometricLocalization ι v x)

variable {v E W}

/-- Conjugacy by the geometric kernel in (3.20). -/
def BandConjugate (L L' : LocalizingMap v E W) : Prop :=
  ∃ p, ∀ w, L'.map w = (E.incl p)⁻¹ * L.map w * E.incl p

variable {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Z : Subgroup G} {H : Type w'} [Group H]
  [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H] {D : Subgroup H}

/-- The change of coefficient points along the chosen embedding, with the
compatibilities needed for a pair `[Z → G]` and its local counterpart. -/
structure CoefficientMap (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)
    {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
    {H : Type w'} [Group H] [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]
    (Z : Subgroup G) (D : Subgroup H) where
  map : G →* H
  map_smul : ∀ (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) g,
    map (decomp ι v σ • g) = σ • map g
  map_mem : ∀ g ∈ Z, map g ∈ D

variable (L : LocalizingMap v E W) (f : CoefficientMap ι v Z D)

/-- Composing with the map on bands and applying the coefficient map. -/
def localizeHom (g : P ι (AlgebraicClosure F) →* G) :
    U (Completion v) (AlgebraicClosure (Completion v)) →* H :=
  f.map.comp (g.comp (geometricLocalization ι v).toMonoidHom)

theorem localizeHom_algebraic (g : P ι (AlgebraicClosure F) →* G) (hg : IsLocallyConstant g) :
    IsAlgebraicHom (localizeHom f g) := by
  obtain ⟨i, ψ, hψ⟩ := exists_factor_of_locallyConstant g hg
  refine ⟨i.atPlace ι v, f.map.comp (ψ.comp
    ((LevelPoints.extendEquiv ι i v).symm.toMonoidHom.comp (levelLocalization ι i v))), ?_⟩
  rw [hψ]
  rfl

/-- The right vertical arrow of the diagram following (3.19). -/
def localizeInvariantHom (g : InvariantHom ι Z) :
    Rigid.InvariantHom (Completion v) (AlgebraicClosure (Completion v)) D :=
  ⟨localizeHom f g.val, localizeHom_algebraic f g.val g.property.1,
    fun x => f.map_mem _ (g.property.2.1 _), fun σ x => by
      change f.map (g.val (geometricLocalization ι v (σ • x))) =
        σ • f.map (g.val (geometricLocalization ι v x))
      rw [geometricLocalization_smul, g.property.2.2, f.map_smul]⟩

/-- Localization at the level of cocycles, for a fixed lift of the Galois map. -/
def localizeCocycle (z : RigidCocycle E G Z) : Rigid.RigidCocycle W H D :=
  ⟨⟨fun w => f.map (z.val.val (L.map w)), fun a b => by
      change f.map (z.val.val (L.map (a * b))) =
        f.map (z.val.val (L.map a)) * W.proj a • f.map (z.val.val (L.map b))
      rw [map_mul, z.val.property, map_mul, E.smul_def, L.proj_map, f.map_smul]⟩,
    (z.property.1.comp_continuous L.map.continuous).comp f.map,
    localizeHom f (restrictCocycle E z),
    localizeHom_algebraic f _ (z.property.1.comp_continuous E.incl.continuous),
    fun x => f.map_mem _ (z.property.2 _), fun x => by
      change f.map (z.val.val (L.map (W.incl x))) =
        f.map (z.val.val (E.incl (geometricLocalization ι v x)))
      rw [L.map_incl]⟩

theorem localizeCocycle_apply (z : RigidCocycle E G Z) (w : W.carrier) :
    (localizeCocycle L f z).val.val w = f.map (z.val.val (L.map w)) := rfl

theorem restrict_localizeCocycle (z : RigidCocycle E G Z) :
    Rigid.restrictCocycle W (localizeCocycle L f z) = localizeHom f (restrictCocycle E z) := by
  ext x
  rw [Rigid.restrictCocycle_apply, localizeCocycle_apply, L.map_incl]
  rfl

/-- Localization (3.19) on cohomology classes. -/
def localization : RigidH1 E G Z → Rigid.RigidH1 W H D :=
  Quotient.lift (fun z => Rigid.RigidH1.mk W (localizeCocycle L f z)) fun z z' h => by
    obtain ⟨a, ha⟩ := h
    refine Quotient.sound ⟨f.map a, fun w => ?_⟩
    change f.map (z'.val.val (L.map w)) =
      (f.map a)⁻¹ * f.map (z.val.val (L.map w)) * W.proj w • f.map a
    rw [ha, map_mul, map_mul, map_inv, E.smul_def, L.proj_map, f.map_smul]

theorem restriction_localization (hZ : Z ≤ Subgroup.center G) (hD : D ≤ Subgroup.center H)
    (hDσ : ∀ (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) g, g ∈ D → σ • g ∈ D)
    (c : RigidH1 E G Z) : Rigid.restriction W hD hDσ (localization L f c) =
      localizeInvariantHom f (restriction E hZ c) := by
  refine Quotient.inductionOn c fun z => ?_
  exact Subtype.ext (restrict_localizeCocycle L f z)

/-- Changes by elements of the coefficient subgroup alone. For central `D` this
is precisely the relation of differing by an inflated `D`-coboundary. -/
def centralSetoid (W : UExtension (Completion v) (AlgebraicClosure (Completion v)))
    (D : Subgroup H) : Setoid (Rigid.RigidCocycle W H D) where
  r z z' := ∃ a ∈ D, ∀ w, z'.val.val w = a⁻¹ * z.val.val w * W.proj w • a
  iseqv := by
    refine ⟨fun z => ⟨1, D.one_mem, fun w => ?_⟩, ?_, ?_⟩
    · rw [inv_one, one_mul, smul_one, mul_one]
    · rintro z z' ⟨a, ha, h⟩
      refine ⟨a⁻¹, D.inv_mem ha, fun w => ?_⟩
      rw [h, inv_inv, smul_inv', ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        mul_inv_cancel_right]
    · rintro z z' z'' ⟨a, ha, h⟩ ⟨b, hb, k⟩
      refine ⟨a * b, D.mul_mem ha hb, fun w => ?_⟩
      rw [k, h, mul_inv_rev, smul_mul']
      simp only [mul_assoc]

/-- Localized cocycle modulo the central coboundaries, as on p. 44. -/
def localizationModCenter (z : RigidCocycle E G Z) : Quotient (centralSetoid W D) :=
  Quotient.mk _ (localizeCocycle L f z)

/-- Passing from the central quotient to ordinary local rigid cohomology. -/
def forgetCentralQuotient : Quotient (centralSetoid W D) → Rigid.RigidH1 W H D :=
  Quotient.lift (Rigid.RigidH1.mk W) fun _ _ h => by
    obtain ⟨a, _, ha⟩ := h
    exact Quotient.sound ⟨a, ha⟩

theorem forget_localizationModCenter (z : RigidCocycle E G Z) :
    forgetCentralQuotient (localizationModCenter L f z) = localization L f (RigidH1.mk E z) := rfl

variable {L} {L' : LocalizingMap v E W}

/-- Conjugating a localizing map by a band element changes the localized
cocycle by the coboundary of the image of that element. -/
theorem localizeCocycle_conjugate (z : RigidCocycle E G Z) (p : P ι (AlgebraicClosure F))
    (hp : ∀ w, L'.map w = (E.incl p)⁻¹ * L.map w * E.incl p) (w : W.carrier) :
    (localizeCocycle L' f z).val.val w = (f.map (restrictCocycle E z p))⁻¹ *
      (localizeCocycle L f z).val.val w * W.proj w • f.map (restrictCocycle E z p) := by
  have hinv : z.val.val (E.incl p)⁻¹ = (restrictCocycle E z p)⁻¹ := by
    rw [← map_inv, ← restrictCocycle_apply, map_inv]
  rw [localizeCocycle_apply, localizeCocycle_apply, hp, z.val.property, z.val.property,
    E.smul_def, E.smul_def, map_mul E.proj, map_inv E.proj, E.proj_incl, inv_one, one_smul,
    one_mul, L.proj_map, hinv, map_mul, map_mul, map_inv, f.map_smul, restrictCocycle_apply]

theorem localizationModCenter_congr (h : BandConjugate L L') (z : RigidCocycle E G Z) :
    localizationModCenter L f z = localizationModCenter L' f z := by
  obtain ⟨p, hp⟩ := h
  exact Quotient.sound ⟨f.map (restrictCocycle E z p), f.map_mem _ (z.property.2 p),
    localizeCocycle_conjugate f z p hp⟩

theorem localization_congr (h : BandConjugate L L') : localization L f = localization L' f := by
  funext c
  refine Quotient.inductionOn c fun z => ?_
  exact congrArg forgetCentralQuotient (localizationModCenter_congr f h z)

end Langlands.Endoscopy.Rigid.Global
