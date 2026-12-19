import Langlands.Endoscopy.Weighted.TameQuotient
import Langlands.Endoscopy.Weighted.TameRootNonzero
import Langlands.Galois.Local.AbsoluteProof
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Finite unramified quotients through the framed residue action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v w

section Residue

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local instance tameQuotientNormedField : NontriviallyNormedField F := localNormedField F
local instance tameQuotientUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance tameQuotientComplete : CompleteSpace F := localNormedField_complete F
local instance tameQuotientResidueFinite : Finite (ResidueField (baseIntegers F)) :=
  localResidue_finite F

variable (F) in
/-- The inclusion of residue fields, with the integers of the separable closure
written as spectral integers. -/
def unramifiedResidueMap :
    ResidueField (fixedFieldIntegers F) →+*
      ResidueField (extensionIntegers F (SeparableClosure F)) :=
  fixedFieldResidueInclusion F

theorem unramifiedResidueMap_residue (x : fixedFieldIntegers F) :
    unramifiedResidueMap F (residue _ x) = residue _ (fixedFieldIntegerInclusion F x) :=
  rfl

theorem unramifiedResidueMap_base (y : ResidueField (baseIntegers F)) :
    unramifiedResidueMap F (residueToFixedField F (localResidueEquiv F y)) =
      algebraMap _ (ResidueField (extensionIntegers F (SeparableClosure F))) y :=
  (RingHom.congr_fun (fixedFieldResidueInclusion_comp_residueToFixedField F) _).trans
    (residueToSepClosure_localResidueEquiv F y)

variable (F) in
/-- The residue field of the inertia fixed field is the whole residue field of the
separable closure. -/
theorem unramifiedResidueMap_bijective :
    Function.Bijective (unramifiedResidueMap F) := by
  have hc := fixedFieldResidueIsAlgClosure F
  let := (residueToFixedField F).toAlgebra
  have : IsAlgClosed (ResidueField (fixedFieldIntegers F)) := hc.isAlgClosed
  refine IsAlgClosed.ringHom_bijective_of_isIntegral _ fun x => ?_
  have hcomp : (unramifiedResidueMap F).comp
      ((residueToFixedField F).comp (localResidueEquiv F).toRingHom) =
      algebraMap (ResidueField (baseIntegers F))
        (ResidueField (extensionIntegers F (SeparableClosure F))) :=
    RingHom.ext unramifiedResidueMap_base
  apply RingHom.IsIntegralElem.of_comp
    (f := (residueToFixedField F).comp (localResidueEquiv F).toRingHom)
  rw [hcomp]
  exact Algebra.IsIntegral.isIntegral (R := ResidueField (baseIntegers F)) x

variable (F) in
/-- The inclusion of residue fields as an isomorphism. -/
def unramifiedResidueEquiv :
    ResidueField (fixedFieldIntegers F) ≃+*
      ResidueField (extensionIntegers F (SeparableClosure F)) :=
  RingEquiv.ofBijective (unramifiedResidueMap F) (unramifiedResidueMap_bijective F)

theorem unramifiedResidueEquiv_residue (x : fixedFieldIntegers F) :
    unramifiedResidueEquiv F (residue _ x) = residue _ (fixedFieldIntegerInclusion F x) :=
  rfl

/-- The frame coordinates on the residue field of the separable closure. -/
def TameFrame.closureResidue (B : TameFrame A) :
    ResidueField (extensionIntegers F (SeparableClosure F)) ≃+* AlgebraicClosure k :=
  (unramifiedResidueEquiv F).symm.trans B.residue

/-- The base coordinates on the residue field of the unit ball. -/
def FieldFrame.baseResidue (A : FieldFrame k F) : ResidueField (baseIntegers F) ≃+* k :=
  (localResidueEquiv F).trans A.residue

theorem TameFrame.closureResidue_algebraMap (B : TameFrame A) (x : ResidueField (baseIntegers F)) :
    B.closureResidue (algebraMap _ (ResidueField (extensionIntegers F (SeparableClosure F))) x) =
      algebraMap k (AlgebraicClosure k) (A.baseResidue x) := by
  rw [← unramifiedResidueMap_base]
  change B.residue ((unramifiedResidueEquiv F).symm (unramifiedResidueEquiv F _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact B.residue_base _

/-- The residue action of the absolute Galois group in frame coordinates. -/
def TameFrame.residueAction (B : TameFrame A) :
    Gal(SeparableClosure F/F) →* Gal(AlgebraicClosure k/k) :=
  (semilinearAutCongr A.baseResidue B.closureResidue B.closureResidue_algebraMap).toMonoidHom.comp
    (residueHom F (SeparableClosure F))

theorem TameFrame.residueAction_continuous (B : TameFrame A) : Continuous B.residueAction :=
  (semilinearAutCongr_continuous A.baseResidue B.closureResidue
    B.closureResidue_algebraMap).comp (residueHom_continuous F (SeparableClosure F))

theorem TameFrame.residueAction_surjective (B : TameFrame A) :
    Function.Surjective B.residueAction :=
  (semilinearAutCongr A.baseResidue B.closureResidue B.closureResidue_algebraMap).surjective.comp
    (residueHom_surjective F (SeparableClosure F))

theorem TameFrame.residueAction_ker (B : TameFrame A) :
    B.residueAction.ker = separableInertia F := by
  ext g
  rw [MonoidHom.mem_ker, separableInertia_eq_ker, MonoidHom.mem_ker]
  exact (semilinearAutCongr A.baseResidue B.closureResidue B.closureResidue_algebraMap).map_eq_one_iff

/-- The residue action is computed on integers of the inertia fixed field. -/
theorem TameFrame.residueAction_residue (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (x y : fixedFieldIntegers F)
    (h : g ((x : inertiaFixedField F) : SeparableClosure F) =
      ((y : inertiaFixedField F) : SeparableClosure F)) :
    B.residueAction g (B.residue (IsLocalRing.residue _ x)) = B.residue (IsLocalRing.residue _ y) := by
  let x' : extensionIntegers F (SeparableClosure F) := ⟨_, x.2⟩
  let y' : extensionIntegers F (SeparableClosure F) := ⟨_, y.2⟩
  have h1 : B.closureResidue.symm (B.residue (IsLocalRing.residue _ x)) = IsLocalRing.residue _ x' := by
    change unramifiedResidueEquiv F (B.residue.symm (B.residue _)) = _
    rw [RingEquiv.symm_apply_apply]
    rfl
  have h2 : integerAut F (SeparableClosure F) g x' = y' := Subtype.ext h
  have h3 : B.closureResidue (IsLocalRing.residue _ y') = B.residue (IsLocalRing.residue _ y) := by
    change B.residue ((unramifiedResidueEquiv F).symm
      (unramifiedResidueEquiv F (IsLocalRing.residue _ y))) = _
    rw [RingEquiv.symm_apply_apply]
  change B.closureResidue (residueHom F (SeparableClosure F) g
    (B.closureResidue.symm (B.residue (IsLocalRing.residue _ x)))) = _
  rw [h1, residueHom_apply, h2, h3]

end Residue

section Roots

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local instance tameQuotientNormedField' : NontriviallyNormedField F := localNormedField F
local instance tameQuotientUltrametric' : IsUltrametricDist F := localNormedField_ultrametric F
local instance tameQuotientComplete' : CompleteSpace F := localNormedField_complete F

/-- Galois automorphisms preserve the inertia fixed field. -/
theorem apply_mem_inertiaFixedField (g : Gal(SeparableClosure F/F)) {x : SeparableClosure F}
    (hx : x ∈ inertiaFixedField F) : g x ∈ inertiaFixedField F := by
  rw [mem_inertiaFixedField_iff] at hx ⊢
  intro σ hσ
  have h := hx _ ((separableInertia_normal F).conj_mem σ hσ g⁻¹)
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  calc σ (g x) = g (g⁻¹ (σ (g x))) := by
        rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    _ = g x := by rw [h]

/-- Roots of unity of order prime to the residue characteristic are unramified. -/
theorem TameFrame.mem_inertiaFixedField_of_pow_eq_one (B : TameFrame A)
    (e : TameIndex (ringChar k)) {z : SeparableClosure F} (hz : z ^ e.val = 1) :
    z ∈ inertiaFixedField F := by
  have he0 : e.val ≠ 0 := e.property.1.ne'
  let a : extensionIntegers F (SeparableClosure F) := ⟨z, mem_integers_of_pow_eq_one F he0 hz⟩
  have ha : a ^ e.val = 1 := Subtype.ext (by simpa [a] using hz)
  have hunit : IsUnit (e.val : extensionIntegers F (SeparableClosure F)) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    intro h
    apply e.property.2
    apply (ringChar.spec k e.val).mp
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_natCast, map_zero, ← map_natCast B.closureResidue, h, map_zero]
  rw [mem_inertiaFixedField_iff]
  intro σ hσ
  have h := (mem_separableInertia_iff F σ).mp hσ a
  have hσa : (integerAut F (SeparableClosure F) σ a) ^ e.val = 1 := by
    rw [← map_pow, ha, map_one]
  have := eq_of_pow_eq_one_of_sub_mem hunit hσa ha
    (by rw [← residue_eq_zero_iff, map_sub, h, sub_self])
  exact congrArg Subtype.val this

theorem TameFrame.ratio_pow (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e : TameIndex (ringChar k)) : (g (B.root e) / B.root e) ^ e.val = 1 := by
  rw [div_pow, ← map_pow, B.root_pow, AlgEquiv.commutes, div_self]
  rw [← B.root_pow]
  exact pow_ne_zero _ (B.root_ne_zero e)

/-- The ratio `g(π_e)/π_e` as an integer of the inertia fixed field. -/
def TameFrame.rootRatio (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e : TameIndex (ringChar k)) : fixedFieldIntegers F :=
  ⟨⟨g (B.root e) / B.root e, B.mem_inertiaFixedField_of_pow_eq_one e (B.ratio_pow g e)⟩,
    mem_integers_of_pow_eq_one F e.property.1.ne' (B.ratio_pow g e)⟩

theorem TameFrame.rootRatio_pow (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e : TameIndex (ringChar k)) : B.rootRatio g e ^ e.val = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  exact B.ratio_pow g e

theorem TameFrame.rootRatio_compatible (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e m : TameIndex (ringChar k)) (hem : e.val ∣ m.val) :
    B.rootRatio g m ^ (m.val / e.val) = B.rootRatio g e := by
  apply Subtype.ext
  apply Subtype.ext
  change (g (B.root m) / B.root m) ^ (m.val / e.val) = g (B.root e) / B.root e
  rw [div_pow, ← map_pow, B.compatible e m hem]

theorem TameFrame.apply_root (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e : TameIndex (ringChar k)) :
    g (B.root e) = ((B.rootRatio g e : inertiaFixedField F) : SeparableClosure F) * B.root e :=
  (div_mul_cancel₀ _ (B.root_ne_zero e)).symm

/-- Absolute Galois automorphisms preserve the generated extension. -/
theorem TameFrame.map_tameField_le (B : TameFrame A) (g : Gal(SeparableClosure F/F)) :
    B.tameField.map (g : SeparableClosure F →ₐ[F] SeparableClosure F) ≤ B.tameField := by
  rw [IntermediateField.map_le_iff_le_comap]
  refine sup_le (fun x hx => ?_) ?_
  · exact (le_sup_left : inertiaFixedField F ≤ B.tameField) (apply_mem_inertiaFixedField g hx)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨e, rfl⟩
    change g (B.root e) ∈ B.tameField
    rw [B.apply_root g e]
    exact mul_mem ((le_sup_left : inertiaFixedField F ≤ B.tameField) (B.rootRatio g e).1.2)
      (B.rootElement e).2

/-- The generated extension is normal over the base field. -/
instance TameFrame.normal (B : TameFrame A) : Normal F B.tameField :=
  IntermediateField.normal_iff_forall_map_le'.mpr B.map_tameField_le

end Roots

section Operator

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local instance tameQuotientNormedField'' : NontriviallyNormedField F := localNormedField F
local instance tameQuotientUltrametric'' : IsUltrametricDist F := localNormedField_ultrametric F
local instance tameQuotientComplete'' : CompleteSpace F := localNormedField_complete F

/-- The residue of the ratio `g(π_e)/π_e` in frame coordinates. -/
def TameFrame.rootUnit (B : TameFrame A) (g : Gal(SeparableClosure F/F))
    (e : TameIndex (ringChar k)) : (AlgebraicClosure k)ˣ :=
  Units.ofPowEqOne (B.residue (IsLocalRing.residue _ (B.rootRatio g e))) e.val
    (by rw [← map_pow, ← map_pow, B.rootRatio_pow, map_one, map_one]) e.property.1.ne'

/-- The compatible family of residues of the ratios on the chosen roots. -/
def TameFrame.rootFamily (B : TameFrame A) (g : Gal(SeparableClosure F/F)) :
    TameRoots (AlgebraicClosure k) (ringChar k) :=
  ⟨fun e => B.rootUnit g e,
    fun e => Units.ext (by
      change B.residue (IsLocalRing.residue _ (B.rootRatio g e)) ^ e.val = 1
      rw [← map_pow, ← map_pow, B.rootRatio_pow, map_one, map_one]),
    fun e m hem => Units.ext (by
      change B.residue (IsLocalRing.residue _ (B.rootRatio g m)) ^ (m.val / e.val) =
        B.residue (IsLocalRing.residue _ (B.rootRatio g e))
      rw [← map_pow, ← map_pow, B.rootRatio_compatible g e m hem])⟩

/-- The tame operator of an absolute Galois automorphism. -/
def TameFrame.operatorOf (B : TameFrame A) (g : Gal(SeparableClosure F/F)) : TameOperator k :=
  ⟨B.residueAction g, B.rootFamily g⟩

/-- The operator of `g` realizes the restriction of `g` to the generated extension. -/
theorem TameFrame.operatorOf_realizes (B : TameFrame A) (g : Gal(SeparableClosure F/F)) :
    (B.operatorOf g).Realizes B (g.restrictNormal B.tameField) := by
  refine ⟨fun x => ?_, fun e => ?_⟩
  · let y : fixedFieldIntegers F :=
      ⟨⟨g ((x : inertiaFixedField F) : SeparableClosure F),
        apply_mem_inertiaFixedField g (x : inertiaFixedField F).2⟩,
        (integerAut F (SeparableClosure F) g ⟨_, x.2⟩).2⟩
    refine ⟨y, Subtype.ext (AlgEquiv.restrictNormal_apply _ g _), ?_⟩
    exact (B.residueAction_residue g x y rfl).symm
  · refine ⟨B.rootRatio g e, Subtype.ext ?_, rfl⟩
    exact (AlgEquiv.restrictNormal_apply _ g _).trans (B.apply_root g e)

/-- A realizing operator has the residue action as its first coordinate. -/
theorem TameFrame.residueAction_eq_of_realizes (B : TameFrame A) {g : Gal(SeparableClosure F/F)}
    {τ : TameOperator k} {σ : Gal(B.tameField/F)} (hτ : τ.Realizes B σ)
    (hg : ∀ x : B.tameField, g x.val = (σ x).val) : B.residueAction g = τ.gamma := by
  ext z
  obtain ⟨w, rfl⟩ := B.residue.surjective z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective w
  obtain ⟨y, hy, hres⟩ := hτ.1 x
  rw [← hres]
  exact B.residueAction_residue g x y ((hg (B.fromUnramified x.val)).trans (congrArg Subtype.val hy))

/-- Compatibility through the framed field is equality after the residue action. -/
theorem TameFrame.matchesQuotient_iff (B : TameFrame A) {Γ : Type w} [Group Γ]
    (π : Gal(SeparableClosure F/F) →* Γ) (π₀ : Gal(AlgebraicClosure k/k) →* Γ) :
    B.MatchesQuotient π π₀ ↔ ∀ g, π g = π₀ (B.residueAction g) := by
  constructor
  · intro h g
    exact h g (B.operatorOf g) _ (B.operatorOf_realizes g)
      (fun x => (AlgEquiv.restrictNormal_apply _ g x).symm)
  · intro h g τ σ hτ hg
    rw [h g, B.residueAction_eq_of_realizes hτ hg]

end Operator

/-- Finite continuous unramified quotients correspond through the residue action. -/
theorem tameQuotient : TameQuotientStatement.{u, v, w} := by
  intro k _ _ F _ _ _ _ A B Γ _ _
  have hsurj := B.residueAction_surjective
  have hker := B.residueAction_ker
  refine ⟨fun π hπ hopen hI => ?_, fun π₀ hπ₀ hopen => ?_⟩
  · have hle : B.residueAction.ker ≤ π.ker := by rw [hker]; exact hI
    let π₀ : Gal(AlgebraicClosure k/k) →* Γ :=
      B.residueAction.liftOfRightInverse (Function.surjInv hsurj)
        (Function.rightInverse_surjInv hsurj) ⟨π, hle⟩
    have hcomp : ∀ g, π₀ (B.residueAction g) = π g := fun g =>
      B.residueAction.liftOfRightInverse_comp_apply _ _ ⟨π, hle⟩ g
    have hset : (π₀.ker : Set Gal(AlgebraicClosure k/k)) = B.residueAction '' (π.ker : Set _) := by
      ext γ
      obtain ⟨g, rfl⟩ := hsurj γ
      constructor
      · intro h
        refine ⟨g, ?_, rfl⟩
        change π g = 1
        rw [← hcomp g]
        exact h
      · rintro ⟨g', hg', hgg⟩
        change π₀ _ = 1
        rw [← hgg, hcomp g']
        exact hg'
    refine ⟨π₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro γ
      obtain ⟨g, rfl⟩ := hπ γ
      exact ⟨_, hcomp g⟩
    · have hclosed : IsClosed (π₀.ker : Set Gal(AlgebraicClosure k/k)) := by
        rw [hset]
        exact (((π.ker.isClosed_of_isOpen hopen).isCompact).image
          B.residueAction_continuous).isClosed
      exact π₀.ker.isOpen_of_isClosed_of_finiteIndex hclosed
    · rw [B.matchesQuotient_iff]
      exact fun g => (hcomp g).symm
    · rintro π₁ ⟨-, -, h⟩
      rw [B.matchesQuotient_iff] at h
      ext γ
      obtain ⟨g, rfl⟩ := hsurj γ
      rw [← h g, hcomp g]
  · refine ⟨π₀.comp B.residueAction, ⟨hπ₀.comp hsurj, ?_, ?_, ?_⟩, ?_⟩
    · rw [← MonoidHom.comap_ker, Subgroup.coe_comap]
      exact hopen.preimage B.residueAction_continuous
    · intro g hg
      rw [← hker, MonoidHom.mem_ker] at hg
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hg, map_one]
    · rw [B.matchesQuotient_iff]
      exact fun g => rfl
    · rintro π ⟨-, -, -, h⟩
      rw [B.matchesQuotient_iff] at h
      ext g
      exact h g

end Langlands.Endoscopy.Weighted
