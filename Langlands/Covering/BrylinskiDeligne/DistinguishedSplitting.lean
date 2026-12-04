import Langlands.Covering.BrylinskiDeligne.LocalLGroup

/-! # Splittings of the fundamental extension and distinguished splittings

For first-twist data with pairing `h` on an abelian group `A` and an abelian extension `S` of
`L ⧸ M` by `A`, a splitting of the fundamental extension `E₁ + E₂` is the same as a family
`a ↦ χ̃ a` of characters of the middle group of `S` with `χ̃ a ∘ S.inl = h(·, a)` and
`χ̃ (a a') = (c₁(a, a') ∘ S.rightHom) · χ̃ a · χ̃ a'` (Gan–Gao, Lemma 6.1, first step). Two families
differ by a unique homomorphism from `A` to the character group of `L ⧸ M`, which acts on the
splittings by multiplication (Gan–Gao, Proposition 6.5 (iii)). A splitting of a central extension
induces a splitting of each pushout–pullback that agrees with the canonical splitting over the
kernel of the base map, and `(g, w) ↦ g · s(w)` is an isomorphism from the product onto the
pushout–pullback (Gan–Gao, Theorem 6.6 (iii)).

For the incarnation of a bisector datum `(D, η)` of a split pinning, evaluating `χ̃ a` at the point
`(y, 1)` of the bisector extension over `y ∈ Y_{Q,n}` gives a splitting function `χ(a, y)` with the
properties (b)–(d) of Gan–Gao, Lemma 6.1. A family is distinguished when `χ(a, n y) = 1` for every
`y ∈ Y` (Gan–Gao §6.4, condition (a″)); any two distinguished families differ by a unique twist
by a homomorphism from `Fˣ/Fˣⁿ` into `Z♥ = Hom(Y_{Q,n} / (nY + Y^sc_{Q,n}), ℂˣ)` (Gan–Gao,
Theorem 6.6 (ii)). The bijectivity of the passage to splitting functions and the existence of
distinguished families over `p`-adic fields for a fair bisector (Gan–Gao, Theorem 6.6 (i)) are
recorded as statements. -/

noncomputable section

universe u v w x y

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
  Langlands.GaloisCohomology

namespace Langlands.Covering.Dual

section PushoutPullbackProduct

variable {Z : Type u} {E : Type v} {A : Type w} {G : Type x} {W : Type y}
  [Group Z] [Group E] [Group A] [Group G] [Group W]
variable (S : GroupExtension Z E A) (hS : S.inl.range ≤ Subgroup.center E)
  (ζ : Z →* Subgroup.center G) (ρ : W →* A) (s : S.Splitting)

/-- The kernel `G` of a pushout–pullback extension commutes with the image of the splitting
induced by a splitting of the central extension. -/
theorem commute_inl_pushoutPullbackSplitting (g : G) (w : W) :
    Commute ((pushoutPullbackExtension S hS ζ ρ).inl g) (pushoutPullbackSplitting S hS ζ ρ s w) := by
  have hc := centralPushout_commute S hS ζ g (s (ρ w))
  change (pushoutPullbackExtension S hS ζ ρ).inl g * pushoutPullbackSplitting S hS ζ ρ s w =
    pushoutPullbackSplitting S hS ζ ρ s w * (pushoutPullbackExtension S hS ζ ρ).inl g
  refine Subtype.ext (Prod.ext hc.eq ?_)
  change (1 : W) * w = w * 1
  rw [one_mul, mul_one]

/-- A splitting of an extension whose image commutes with the kernel gives an isomorphism from
the product of the kernel and the base onto the middle group. -/
private theorem bijective_noncommCoprod_splitting {K P B : Type*} [Group K] [Group P] [Group B]
    (T : GroupExtension K P B) (σ : T.Splitting) (comm : ∀ g w, Commute (T.inl g) (σ w)) :
    Function.Bijective (MonoidHom.noncommCoprod T.inl σ.toMonoidHom comm) := by
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨g, w⟩ hgw
    change T.inl g * σ w = 1 at hgw
    have hw : w = 1 := by
      have hr := congrArg T.rightHom hgw
      rwa [map_mul, T.rightHom_inl, one_mul, σ.rightHom_splitting, map_one] at hr
    subst hw
    rw [map_one, mul_one] at hgw
    have hg : g = 1 := T.inl_injective (hgw.trans (map_one _).symm)
    rw [hg]
    rfl
  · intro z
    have hz : z * (σ (T.rightHom z))⁻¹ ∈ T.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, σ.rightHom_splitting, mul_inv_cancel]
    rw [← T.range_inl_eq_ker_rightHom] at hz
    obtain ⟨g, hg⟩ := hz
    refine ⟨(g, T.rightHom z), ?_⟩
    change T.inl g * σ (T.rightHom z) = z
    rw [hg, inv_mul_cancel_right]

/-- The isomorphism `G × W ≅ PushoutPullback`, `(g, w) ↦ g · s(w)`, attached to a splitting `s` of
the central extension. -/
def pushoutPullbackProdEquiv : G × W ≃* PushoutPullback S hS ζ ρ :=
  MulEquiv.ofBijective
    (MonoidHom.noncommCoprod (pushoutPullbackExtension S hS ζ ρ).inl
      (pushoutPullbackSplitting S hS ζ ρ s).toMonoidHom
      (commute_inl_pushoutPullbackSplitting S hS ζ ρ s))
    (bijective_noncommCoprod_splitting _ _ _)

@[simp] theorem pushoutPullbackProdEquiv_apply (g : G) (w : W) :
    pushoutPullbackProdEquiv S hS ζ ρ s (g, w) =
      (pushoutPullbackExtension S hS ζ ρ).inl g * pushoutPullbackSplitting S hS ζ ρ s w :=
  rfl

end PushoutPullbackProduct

namespace FirstTwistData

variable {A : Type u} [CommGroup A] {L : Type v} [AddCommGroup L] [Module ℤ L]
  (D : FirstTwistData A L) {E : Type w} [CommGroup E]
  (S : GroupExtension A E (Multiplicative (L ⧸ D.M)))

/-- Every point of the fundamental extension over `a` is the class of `(s₁(a), (a, χ))` for the
coordinate section `s₁` of the first twist and some character `χ` extending `h(·, a)`. -/
theorem exists_fundamentalMk_sectionMap {a : A} (z : D.Fundamental S)
    (hz : (D.fundamentalExtension S).rightHom z = a) :
    ∃ χ : {χ : Dual.Character E // ∀ b, χ (S.inl b) = D.pairing b a},
      D.fundamentalMk S (D.sectionMap a) a χ.1 (D.projection_sectionMap a) χ.2 = z := by
  obtain ⟨e, a', χ, he, hχ, rfl⟩ := D.fundamentalMk_surjective S z
  have ha : a' = a := (D.fundamentalExtension_rightHom_mk S e a' χ he hχ).symm.trans hz
  subst ha
  have hker : e * (D.sectionMap a')⁻¹ ∈ D.projection.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, D.projection_sectionMap, mul_inv_cancel]
  rw [← D.range_inclusion_eq_ker_projection] at hker
  obtain ⟨ψ, hψ⟩ := hker
  refine ⟨⟨ψ.comp S.rightHom * χ, fun b => by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, S.rightHom_inl, map_one, one_mul, hχ]⟩, ?_⟩
  refine (D.fundamentalMk_inclusion_mul S ψ (D.sectionMap a') a' χ
    (D.projection_sectionMap a') hχ).symm.trans ?_
  exact D.fundamentalMk_congr S _ _ _ _ (by rw [hψ, inv_mul_cancel_right]) rfl rfl

/-- The character in the second coordinate of the class of `(s₁(a), (a, χ))` is unique. -/
theorem fundamentalMk_sectionMap_inj {a : A} {χ χ' : Dual.Character E}
    (hχ : ∀ b, χ (S.inl b) = D.pairing b a) (hχ' : ∀ b, χ' (S.inl b) = D.pairing b a) :
    D.fundamentalMk S (D.sectionMap a) a χ (D.projection_sectionMap a) hχ =
        D.fundamentalMk S (D.sectionMap a) a χ' (D.projection_sectionMap a) hχ' ↔ χ = χ' := by
  refine ⟨fun heq => ?_, fun hc => D.fundamentalMk_congr S _ _ _ _ rfl rfl hc⟩
  obtain ⟨ψ, hψ⟩ := (mem_baerSumRelation D.firstTwist (D.secondTwist S) D.firstTwist_central
    (D.secondTwist_central S) _).mp (QuotientGroup.eq_iff_div_mem.mp heq)
  have h₁ : D.inclusion ψ = 1 := by
    have hfst := congrArg Prod.fst hψ
    change D.inclusion ψ = D.sectionMap a / D.sectionMap a at hfst
    rwa [div_self'] at hfst
  have hψ1 : ψ = 1 := D.inclusion_injective (h₁.trans (map_one _).symm)
  subst hψ1
  have h₂ := congrArg (fun z => (z.2 : A × Dual.Character E).2) hψ
  change ((1 : D.Character).comp S.rightHom)⁻¹ = χ / χ' at h₂
  refine MonoidHom.ext fun t => ?_
  have ht := DFunLike.congr_fun h₂ t
  rw [MonoidHom.inv_apply, MonoidHom.comp_apply, MonoidHom.one_apply, inv_one,
    MonoidHom.div_apply] at ht
  exact (div_eq_one.mp ht.symm)

/-- A family of characters `χ̃ a` of the middle group of `S`, for `a ∈ A`, with `χ̃ a` restricting
to `h(·, a)` along `S.inl` and `χ̃ (a a') = (c₁(a, a') ∘ S.rightHom) · χ̃ a · χ̃ a'`: the data of a
splitting of the fundamental extension `E₁ + E₂` (Gan–Gao, Lemma 6.1). -/
@[ext] structure SplittingFamily where
  /-- The character `χ̃ a`. -/
  toFun : A → Dual.Character E
  /-- `χ̃ a` extends the character `h(·, a)`. -/
  map_inl' : ∀ a b, toFun a (S.inl b) = D.pairing b a
  /-- The defect of multiplicativity of `a ↦ χ̃ a` is the first-twist cocycle. -/
  map_mul' : ∀ a a', toFun (a * a') = (D.c₁ a a').comp S.rightHom * (toFun a * toFun a')

namespace SplittingFamily

variable {D S}

instance : CoeFun (D.SplittingFamily S) fun _ => A → Dual.Character E := ⟨toFun⟩

theorem map_inl (χ : D.SplittingFamily S) (a b : A) : χ a (S.inl b) = D.pairing b a :=
  χ.map_inl' a b

theorem map_mul (χ : D.SplittingFamily S) (a a' : A) :
    χ (a * a') = (D.c₁ a a').comp S.rightHom * (χ a * χ a') :=
  χ.map_mul' a a'

/-- The splitting `a ↦ [(s₁(a), (a, χ̃ a))]` of the fundamental extension. -/
def splitting (χ : D.SplittingFamily S) : (D.fundamentalExtension S).Splitting :=
  D.fundamentalSplitting S χ.toFun χ.map_inl' χ.map_mul'

theorem splitting_apply (χ : D.SplittingFamily S) (a : A) :
    χ.splitting a =
      D.fundamentalMk S (D.sectionMap a) a (χ a) (D.projection_sectionMap a) (χ.map_inl a) :=
  rfl

/-- The character coordinate of the value of a splitting. -/
private def coordinate (s : (D.fundamentalExtension S).Splitting) (a : A) :
    {χ : Dual.Character E // ∀ b, χ (S.inl b) = D.pairing b a} :=
  Classical.choose (D.exists_fundamentalMk_sectionMap S (s a) (s.rightHom_splitting a))

private theorem coordinate_spec (s : (D.fundamentalExtension S).Splitting) (a : A) :
    D.fundamentalMk S (D.sectionMap a) a (coordinate s a).1 (D.projection_sectionMap a)
      (coordinate s a).2 = s a :=
  Classical.choose_spec (D.exists_fundamentalMk_sectionMap S (s a) (s.rightHom_splitting a))

/-- The family of a splitting `s`: `χ̃ a` is the character with `s(a) = [(s₁(a), (a, χ̃ a))]`. -/
def ofSplitting (s : (D.fundamentalExtension S).Splitting) : D.SplittingFamily S where
  toFun a := (coordinate s a).1
  map_inl' a := (coordinate s a).2
  map_mul' a a' := by
    have hs : s (a * a') = s a * s a' := _root_.map_mul s a a'
    rw [← coordinate_spec s (a * a'), ← coordinate_spec s a, ← coordinate_spec s a',
      fundamentalMk_mul] at hs
    have key := D.fundamentalMk_inclusion_mul S (D.c₁ a a') (D.sectionMap (a * a')) (a * a')
      ((coordinate s a).1 * (coordinate s a').1) (D.projection_sectionMap (a * a'))
      (fun b => by
        rw [MonoidHom.mul_apply, (coordinate s a).2, (coordinate s a').2, _root_.map_mul])
    exact (D.fundamentalMk_sectionMap_inj S _ _).mp
      (hs.trans ((D.fundamentalMk_congr S _ _ _ _ (D.sectionMap_mul a a') rfl rfl).trans key))

theorem splitting_ofSplitting (s : (D.fundamentalExtension S).Splitting) :
    (ofSplitting s).splitting = s :=
  DFunLike.ext _ _ fun a => coordinate_spec s a

theorem ofSplitting_splitting (χ : D.SplittingFamily S) : ofSplitting χ.splitting = χ :=
  SplittingFamily.ext (funext fun a =>
    (D.fundamentalMk_sectionMap_inj S (coordinate χ.splitting a).2 (χ.map_inl a)).mp
      (coordinate_spec χ.splitting a))

/-- Splittings of the fundamental extension `E₁ + E₂` are the same as splitting families
(Gan–Gao, Lemma 6.1, first step). -/
def splittingEquiv : D.SplittingFamily S ≃ (D.fundamentalExtension S).Splitting where
  toFun := splitting
  invFun := ofSplitting
  left_inv := ofSplitting_splitting
  right_inv := splitting_ofSplitting

@[simp] theorem splittingEquiv_apply (χ : D.SplittingFamily S) : splittingEquiv χ = χ.splitting :=
  rfl

/-- The twist of a family by a homomorphism `φ` from `A` to the character group of `L ⧸ M`:
`a ↦ (φ(a) ∘ S.rightHom) · χ̃ a`. -/
def twist (χ : D.SplittingFamily S) (φ : A →* D.Character) : D.SplittingFamily S where
  toFun a := (φ a).comp S.rightHom * χ a
  map_inl' a b := by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, S.rightHom_inl, map_one, one_mul, χ.map_inl]
  map_mul' a a' := by
    refine MonoidHom.ext fun t => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, _root_.map_mul, χ.map_mul]
    ac_rfl

theorem twist_apply (χ : D.SplittingFamily S) (φ : A →* D.Character) (a : A) :
    χ.twist φ a = (φ a).comp S.rightHom * χ a :=
  rfl

/-- The twisted family gives the splitting multiplied by `φ`: `a ↦ φ(a) · s(a)`. -/
theorem splitting_twist (χ : D.SplittingFamily S) (φ : A →* D.Character) (a : A) :
    (χ.twist φ).splitting a = (D.fundamentalExtension S).inl (φ a) * χ.splitting a := by
  rw [fundamentalExtension_inl, splitting_apply, splitting_apply, fundamentalMk_mul]
  refine (D.fundamentalMk_inclusion_mul S (φ a) (D.sectionMap a) a (χ a)
    (D.projection_sectionMap a) (χ.map_inl a)).symm.trans ?_
  exact D.fundamentalMk_congr S _ _ _ _ rfl (one_mul a).symm (one_mul (χ a)).symm

/-- A character of the middle group of `S` that is trivial on `S.inl` factors through
`S.rightHom`. -/
private theorem exists_comp_rightHom_eq (ψ : Dual.Character E) (hψ : ∀ b, ψ (S.inl b) = 1) :
    ∃ φ : D.Character, φ.comp S.rightHom = ψ := by
  have hker : S.rightHom.ker ≤ ψ.ker := by
    intro t ht
    rw [← S.range_inl_eq_ker_rightHom] at ht
    obtain ⟨b, rfl⟩ := ht
    exact hψ b
  exact ⟨S.rightHom.liftOfRightInverse _ (Function.rightInverse_surjInv S.rightHom_surjective)
    ⟨ψ, hker⟩, S.rightHom.liftOfRightInverse_comp _ _ _⟩

/-- Any two splitting families differ by a unique twist (Gan–Gao, Proposition 6.5 (iii)). -/
theorem existsUnique_twist (χ χ' : D.SplittingFamily S) :
    ∃! φ : A →* D.Character, χ.twist φ = χ' := by
  have hex : ∀ a, ∃ φ : D.Character, φ.comp S.rightHom = χ' a * (χ a)⁻¹ := fun a =>
    exists_comp_rightHom_eq (D := D) (χ' a * (χ a)⁻¹) fun b => by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, χ'.map_inl, χ.map_inl, mul_inv_cancel]
  choose f hf using hex
  have hcancel : ∀ φ φ' : D.Character, φ.comp S.rightHom = φ'.comp S.rightHom → φ = φ' :=
    fun φ φ' hφ => (MonoidHom.cancel_right S.rightHom_surjective).mp hφ
  let φ : A →* D.Character := MonoidHom.mk' f fun a a' => hcancel _ _ (by
    rw [MonoidHom.mul_comp, hf, hf, hf]
    refine MonoidHom.ext fun t => ?_
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, χ.map_mul, χ'.map_mul,
      MonoidHom.comp_apply]
    simp only [← div_eq_mul_inv]
    rw [div_mul_div_comm, mul_div_mul_left_eq_div])
  have htw : χ.twist φ = χ' := SplittingFamily.ext (funext fun a => by
    change (f a).comp S.rightHom * χ a = χ' a
    rw [hf]
    exact inv_mul_cancel_right (χ' a) (χ a))
  refine ⟨φ, htw, fun φ' hφ' => MonoidHom.ext fun a => hcancel _ _ ?_⟩
  have ha := congrArg (fun ξ : D.SplittingFamily S => ξ a) (hφ'.trans htw.symm)
  change (φ' a).comp S.rightHom * χ a = (φ a).comp S.rightHom * χ a at ha
  exact mul_right_cancel ha

end SplittingFamily

section LGroup

variable {D S} {G : Type x} [Group G] {W : Type y} [Group W]
  (ζ : D.Character →* Subgroup.center G) (ρ : W →* A)

/-- The splitting of the L-group extension induced by a splitting family: `w ↦ (s(ρ(w)), w)`. -/
def SplittingFamily.lGroupSplitting (χ : D.SplittingFamily S) :
    (D.lGroupExtension S ζ ρ).Splitting :=
  pushoutPullbackSplitting _ _ ζ ρ χ.splitting

/-- The induced splitting agrees with the canonical splitting over the kernel of `ρ`. -/
theorem SplittingFamily.lGroupSplitting_ker (χ : D.SplittingFamily S) (w : ρ.ker) :
    χ.lGroupSplitting ζ ρ w = D.lGroupKerSplitting S ζ ρ w :=
  pushoutPullbackSplitting_ker _ _ ζ ρ χ.splitting w

end LGroup

end FirstTwistData

end Langlands.Covering.Dual

namespace Langlands.Covering.BrylinskiDeligne

section Family

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p} {E : Type v} [Group E]
    (𝔈 : LatticeDatum p Q E) (n : ℕ) [NeZero n] (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)

/-- A splitting family of a lattice datum: characters `χ̃ a` of `E_{Q,n} / s_f(Y^sc_{Q,n})`, for
`a ∈ Fˣ/Fˣⁿ`, extending `h(·, a)` and with defect of multiplicativity the first-twist cocycle
`c₁(a, a')(y) = h(a, a') ^ Q(y)` (Gan–Gao, Lemma 6.1). -/
abbrev SplittingCharacterFamily : Type _ :=
  (firstTwistData Q n h).SplittingFamily (secondTwistLatticeExtension 𝔈 n)

/-- Splittings of the fundamental extension of a lattice datum are the same as splitting families
(Gan–Gao, Lemma 6.1, first step). -/
def fundamentalSplittingEquiv :
    SplittingCharacterFamily 𝔈 n h ≃ (fundamentalExtension 𝔈 n h).Splitting :=
  Dual.FirstTwistData.SplittingFamily.splittingEquiv

end Family

section Bisector

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p} (δ : BisectorDatum p Q)
    (n : ℕ) [NeZero n]

/-- The point `((y, 1), y)` of the pullback of the bisector extension to `Y_{Q,n}`. -/
def bisectorCongruencePoint (y : congruenceLattice (polarization Q.form) n) :
    Pullback δ.incarnation.extension.rightHom (congruenceLatticeHom Q n) :=
  ⟨(LatticeSignExtension.mk F δ.bisector.form (y : cocharacterLattice p.torus) 1,
    Multiplicative.ofAdd y), rfl⟩

/-- The class of `((y, 1), y)` in `E_{Q,n} / s_f(Y^sc_{Q,n})`. -/
def bisectorLatticePoint (y : congruenceLattice (polarization Q.form) n) :
    SecondTwistLattice δ.incarnation n :=
  QuotientGroup.mk' _ (toCongruenceExtension δ.incarnation n (bisectorCongruencePoint δ n y))

omit [NeZero n] in
/-- The product of two bisector points: `(y₁, 1) (y₂, 1) = (-1) ^ D(y₁, y₂) · (y₁ + y₂, 1)`. -/
theorem bisectorCongruencePoint_mul (y₁ y₂ : congruenceLattice (polarization Q.form) n) :
    bisectorCongruencePoint δ n y₁ * bisectorCongruencePoint δ n y₂ =
      (congruencePullback δ.incarnation n).inl
          ((-1 : Fˣ) ^ δ.bisector.form (y₁ : cocharacterLattice p.torus) y₂) *
        bisectorCongruencePoint δ n (y₁ + y₂) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change LatticeSignExtension.mk F δ.bisector.form (y₁ : cocharacterLattice p.torus) 1 *
        LatticeSignExtension.mk F δ.bisector.form (y₂ : cocharacterLattice p.torus) 1 =
      LatticeSignExtension.mk F δ.bisector.form 0
          ((-1 : Fˣ) ^ δ.bisector.form (y₁ : cocharacterLattice p.torus) y₂) *
        LatticeSignExtension.mk F δ.bisector.form
          ((y₁ + y₂ : congruenceLattice (polarization Q.form) n) : cocharacterLattice p.torus) 1
    rw [LatticeSignExtension.mk_mul, LatticeSignExtension.mk_mul]
    congr 1
    · simp
    · simp
  · change Multiplicative.ofAdd y₁ * Multiplicative.ofAdd y₂ =
      1 * Multiplicative.ofAdd (y₁ + y₂)
    rw [one_mul]
    rfl

/-- The product of two bisector points in `E_{Q,n} / s_f(Y^sc_{Q,n})`. -/
theorem bisectorLatticePoint_mul (y₁ y₂ : congruenceLattice (polarization Q.form) n) :
    bisectorLatticePoint δ n y₁ * bisectorLatticePoint δ n y₂ =
      (secondTwistLatticeExtension δ.incarnation n).inl
          (QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ) ^
            δ.bisector.form (y₁ : cocharacterLattice p.torus) y₂) *
        bisectorLatticePoint δ n (y₁ + y₂) := by
  rw [bisectorLatticePoint, bisectorLatticePoint, bisectorLatticePoint, ← map_mul, ← map_mul,
    bisectorCongruencePoint_mul, map_mul, toCongruenceExtension_inl,
    map_zpow (QuotientGroup.mk' (unitsPow F n)), map_mul]
  rfl

/-- The image of a bisector point in `Y_{Q,n} / Y^sc_{Q,n}` is the class of `y`. -/
theorem rightHom_bisectorLatticePoint (y : congruenceLattice (polarization Q.form) n) :
    (secondTwistLatticeExtension δ.incarnation n).rightHom (bisectorLatticePoint δ n y) =
      Multiplicative.ofAdd (Submodule.Quotient.mk y) :=
  rfl

/-- For the incarnation of `(D, η)`, the point of the pullback over the modified simple coroot
`α_{Q,n}^∨` defining `s_f` is `η(α_{Q,n}^∨) · (α_{Q,n}^∨, 1)`. -/
theorem modifiedSimpleCorootPoint_incarnation (i : p.base.support) :
    modifiedSimpleCorootPoint δ.incarnation n i =
      (congruencePullback δ.incarnation n).inl
          (δ.eta (Multiplicative.ofAdd (modifiedCorootScale Q n i • simpleCorootBasis p i))) *
        bisectorCongruencePoint δ n (modifiedSimpleCoroot Q n i) := by
  have hc := congrArg Prod.fst (incarnation_comparison_modifiedSimpleCorootLift (F := F) n δ i)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((δ.incarnation.comparison (modifiedSimpleCorootLift Q n i) : Pullback _ _) :
        δ.Carrier × Multiplicative (CorootLattice p)).1 =
      LatticeSignExtension.mk F δ.bisector.form 0
          (δ.eta (Multiplicative.ofAdd (modifiedCorootScale Q n i • simpleCorootBasis p i))) *
        LatticeSignExtension.mk F δ.bisector.form
          ((modifiedSimpleCoroot Q n i : congruenceLattice (polarization Q.form) n) :
            cocharacterLattice p.torus) 1
    rw [hc, LatticeSignExtension.mk_mul, coe_modifiedCoroot]
    simp
  · change Multiplicative.ofAdd (modifiedCoroot Q n i) =
      1 * Multiplicative.ofAdd (modifiedSimpleCoroot Q n i)
    rw [one_mul]

/-- In `E_{Q,n} / s_f(Y^sc_{Q,n})` the bisector point over `α_{Q,n}^∨` is the inverse of the class of
`η(α_{Q,n}^∨)`. -/
theorem inl_mul_bisectorLatticePoint_modifiedSimpleCoroot (i : p.base.support) :
    (secondTwistLatticeExtension δ.incarnation n).inl (QuotientGroup.mk' (unitsPow F n)
        (δ.eta (Multiplicative.ofAdd (modifiedCorootScale Q n i • simpleCorootBasis p i)))) *
      bisectorLatticePoint δ n (modifiedSimpleCoroot Q n i) = 1 := by
  have hpt : QuotientGroup.mk' (congruenceSplitting δ.incarnation n).range
      (toCongruenceExtension δ.incarnation n (modifiedSimpleCorootPoint δ.incarnation n i)) = 1 := by
    rw [← congruenceSplitting_basis]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [modifiedSimpleCorootPoint_incarnation, map_mul, toCongruenceExtension_inl, map_mul] at hpt
  exact hpt

variable (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ)

/-- A splitting function for the bisector datum `(D, η)` and the pairing `h` (Gan–Gao, Lemma 6.1):
a function `χ(a, y)` of `a ∈ Fˣ/Fˣⁿ` and `y ∈ Y_{Q,n}` with
(b) `χ(a, y₁) χ(a, y₂) = χ(a, y₁ + y₂) h(-1, a) ^ D(y₁, y₂)`,
(c) `χ(a, y) χ(b, y) = χ(a b, y) h(a, b) ^ Q(y)`,
(d) `χ(a, α_{Q,n}^∨) = h(η(α_{Q,n}^∨), a)⁻¹` for every simple root `α`.
Condition (a) of Gan–Gao, the invariance under `a ↦ a bⁿ`, is built into the domain `Fˣ/Fˣⁿ`. -/
@[ext] structure SplittingFunction where
  /-- The function `χ(a, y)`. -/
  toFun : UnitsModPow F n → congruenceLattice (polarization Q.form) n → ℂˣ
  /-- Condition (b). -/
  map_add' : ∀ a y₁ y₂, toFun a y₁ * toFun a y₂ =
    toFun a (y₁ + y₂) * h (QuotientGroup.mk' (unitsPow F n) (-1 : Fˣ)) a ^
      δ.bisector.form (y₁ : cocharacterLattice p.torus) y₂
  /-- Condition (c). -/
  map_mul' : ∀ a b y, toFun a y * toFun b y =
    toFun (a * b) y * h a b ^ Q.form (y : cocharacterLattice p.torus)
  /-- Condition (d). -/
  map_modifiedSimpleCoroot' : ∀ a (i : p.base.support),
    toFun a (modifiedSimpleCoroot Q n i) = (h (QuotientGroup.mk' (unitsPow F n)
      (δ.eta (Multiplicative.ofAdd (modifiedCorootScale Q n i • simpleCorootBasis p i)))) a)⁻¹

private theorem firstTwistData_pairing_apply (a b : UnitsModPow F n) :
    (firstTwistData Q n h).pairing a b = h a b :=
  rfl

omit [NeZero n] in
/-- On `Y_{Q,n}` the pairing raised to `2 Q(y)` is trivial, because `n` divides `2 Q(y)`. -/
private theorem pairing_zpow_mul_self (a b : UnitsModPow F n)
    (y : congruenceLattice (polarization Q.form) n) :
    h a b ^ Q.form (y : cocharacterLattice p.torus) *
      h a b ^ Q.form (y : cocharacterLattice p.torus) = 1 := by
  have hdvd : (n : ℤ) ∣ 2 * Q.form (y : cocharacterLattice p.torus) := by
    rw [← polarization_self]
    exact y.property (y : cocharacterLattice p.torus)
  obtain ⟨k, hk⟩ := hdvd
  have hpow : h a b ^ n = 1 := by
    rw [← MonoidHom.pow_apply, ← map_pow, UnitsModPow.pow_eq_one, map_one, MonoidHom.one_apply]
  rw [← zpow_add, ← two_mul, hk, zpow_mul, zpow_natCast, hpow, one_zpow]

variable {δ n h}

/-- The splitting function of a splitting family of the incarnation of `(D, η)`:
`χ(a, y) = χ̃ a ((y, 1))`. -/
def SplittingCharacterFamily.toSplittingFunction
    (χ : SplittingCharacterFamily δ.incarnation n h) : SplittingFunction δ n h where
  toFun a y := χ.toFun a (bisectorLatticePoint δ n y)
  map_add' a y₁ y₂ := by
    rw [← map_mul, bisectorLatticePoint_mul, map_mul, χ.map_inl, firstTwistData_pairing_apply,
      map_zpow, MonoidHom.zpow_apply, mul_comm]
  map_mul' a b y := by
    have hm : χ.toFun (a * b) (bisectorLatticePoint δ n y) =
        h a b ^ Q.form (y : cocharacterLattice p.torus) *
          (χ.toFun a (bisectorLatticePoint δ n y) * χ.toFun b (bisectorLatticePoint δ n y)) :=
      DFunLike.congr_fun (χ.map_mul a b) (bisectorLatticePoint δ n y)
    rw [hm, mul_comm (h a b ^ Q.form (y : cocharacterLattice p.torus)) _,
      mul_assoc _ (h a b ^ Q.form (y : cocharacterLattice p.torus)) _, pairing_zpow_mul_self,
      mul_one]
  map_modifiedSimpleCoroot' a i := by
    have hd := congrArg (χ.toFun a) (inl_mul_bisectorLatticePoint_modifiedSimpleCoroot δ n i)
    rw [map_mul, map_one, χ.map_inl, firstTwistData_pairing_apply] at hd
    exact eq_inv_of_mul_eq_one_right hd

theorem SplittingCharacterFamily.toSplittingFunction_apply
    (χ : SplittingCharacterFamily δ.incarnation n h) (a : UnitsModPow F n)
    (y : congruenceLattice (polarization Q.form) n) :
    χ.toSplittingFunction.toFun a y = χ.toFun a (bisectorLatticePoint δ n y) :=
  rfl

/-- A splitting function is distinguished when `χ(a, n y) = 1` for all `a` and all `y ∈ Y`
(Gan–Gao §6.4, condition (a″): the genuine character is trivial on the image of
`g̃ : y(a) ↦ (n y)(a)`). -/
def SplittingFunction.IsDistinguished (χ : SplittingFunction δ n h) : Prop :=
  ∀ (a : UnitsModPow F n) (y : cocharacterLattice p.torus),
    χ.toFun a ⟨(n : ℤ) • y, smul_mem_congruenceLattice _ n y⟩ = 1

variable (Q n) in
/-- The group `Z♥ = Hom(Y_{Q,n} / (n Y + Y^sc_{Q,n}), ℂˣ)` of Gan–Gao, Theorem 6.6 (ii): the
characters of `Y_{Q,n} / Y^sc_{Q,n}` that are trivial on the classes of `n y` for `y ∈ Y`. -/
def distinguishedCentre : Subgroup (LatticeQuotientCharacter Q n) where
  carrier := {ψ | ∀ y : cocharacterLattice p.torus,
    ψ (Multiplicative.ofAdd (Submodule.Quotient.mk
      (⟨(n : ℤ) • y, smul_mem_congruenceLattice _ n y⟩ :
        congruenceLattice (polarization Q.form) n))) = 1}
  mul_mem' {ψ ψ'} hψ hψ' y := by
    rw [MonoidHom.mul_apply, hψ y, hψ' y, one_mul]
  one_mem' _ := rfl
  inv_mem' {ψ} hψ y := by
    rw [MonoidHom.inv_apply, hψ y, inv_one]

/-- Twisting a distinguished family by `φ` gives a distinguished family exactly when `φ` takes
values in `Z♥`. -/
theorem SplittingCharacterFamily.isDistinguished_twist_iff
    (χ : SplittingCharacterFamily δ.incarnation n h) (hχ : χ.toSplittingFunction.IsDistinguished)
    (φ : UnitsModPow F n →* LatticeQuotientCharacter Q n) :
    (SplittingCharacterFamily.toSplittingFunction (χ.twist φ)).IsDistinguished ↔ ∀ a, φ a ∈ distinguishedCentre Q n := by
  have key : ∀ a (z : congruenceLattice (polarization Q.form) n),
      (SplittingCharacterFamily.toSplittingFunction (χ.twist φ)).toFun a z =
        φ a (Multiplicative.ofAdd (Submodule.Quotient.mk z)) * χ.toSplittingFunction.toFun a z :=
    fun _ _ => rfl
  constructor
  · intro htw a y
    have hy := htw a y
    rw [key, hχ a y, mul_one] at hy
    exact hy
  · intro hφ a y
    rw [key, hχ a y, mul_one]
    exact hφ a y

/-- Any two distinguished families differ by a unique twist by a homomorphism from `Fˣ/Fˣⁿ` to
`Z♥` (Gan–Gao, Theorem 6.6 (ii)). The theorem compares two given families; it does not assert
that a distinguished family exists. -/
theorem SplittingCharacterFamily.existsUnique_distinguished_twist
    (χ χ' : SplittingCharacterFamily δ.incarnation n h)
    (hχ : χ.toSplittingFunction.IsDistinguished) (hχ' : χ'.toSplittingFunction.IsDistinguished) :
    ∃! φ : UnitsModPow F n →* distinguishedCentre Q n,
      χ.twist ((distinguishedCentre Q n).subtype.comp φ) = χ' := by
  obtain ⟨φ₀, hφ₀, huniq⟩ := Dual.FirstTwistData.SplittingFamily.existsUnique_twist χ χ'
  have hmem : ∀ a, φ₀ a ∈ distinguishedCentre Q n :=
    (χ.isDistinguished_twist_iff hχ φ₀).mp (hφ₀ ▸ hχ')
  refine ⟨φ₀.codRestrict _ hmem, hφ₀, fun φ hφ => ?_⟩
  have h₀ := huniq _ hφ
  refine MonoidHom.ext fun a => Subtype.ext ?_
  exact DFunLike.congr_fun h₀ a

/-- The bijectivity of the passage from splitting families to splitting functions, for every
field, bisector datum and pairing (Gan–Gao, Lemma 6.1, second step). -/
def SplittingFunctionBijectiveStatement : Prop :=
  ∀ (F : Type u) [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (Q : WeylInvariantQuadraticForm p) (δ : BisectorDatum p Q) (n : ℕ)
    [NeZero n] (h : UnitsModPow F n →* UnitsModPow F n →* ℂˣ),
    Function.Bijective
      (SplittingCharacterFamily.toSplittingFunction (δ := δ) (n := n) (h := h))

end Bisector

section Existence

variable {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A bisector `D` of `Q` is fair (Weissman, Definition 2.11; Gan–Gao §2.7) when
`D(α^∨, y)` and `D(y, α^∨)` are even for every `y ∈ Y` and every simple coroot `α^∨` with
`Q(α^∨)` even. -/
def Bisector.IsFair (p : SplitPinning G) {Q : QuadraticForm ℤ (cocharacterLattice p.torus)}
    (D : Bisector Q) : Prop :=
  ∀ i : p.base.support, Even (Q (p.rootDatum.coroot i)) →
    ∀ y, Even (D.form (p.rootDatum.coroot i) y) ∧ Even (D.form y (p.rootDatum.coroot i))

/-- The homomorphism `η_n : Y_sc → Fˣ/Fˣⁿ` induced by `η` extends to a homomorphism on the
cocharacter lattice `Y` (the hypothesis of Gan–Gao, Theorem 6.6). -/
def BisectorDatum.EtaExtends {p : SplitPinning G} {Q : WeylInvariantQuadraticForm p}
    (δ : BisectorDatum p Q) (n : ℕ) : Prop :=
  ∃ ψ : Multiplicative (cocharacterLattice p.torus) →* UnitsModPow F n,
    ψ.comp (corootLatticeHom p) = (QuotientGroup.mk' (unitsPow F n)).comp δ.eta

end Existence

/-- The existence of distinguished splittings over `p`-adic fields (Gan–Gao, Theorem 6.6 (i)): for
a fair bisector datum `(D, η)` whose `η_n` extends to `Y`, the fundamental extension built with
the `n`-th Hilbert symbol followed by any character `ε` of `μₙ(F)` has a distinguished splitting
family. -/
def DistinguishedSplittingExistsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (G : GroupScheme (Spec (CommRingCat.of F.Carrier))) [IsAffineHom G.X.hom]
    (P : SplitPinning G) (Q : WeylInvariantQuadraticForm P) (δ : BisectorDatum P Q) (n : ℕ)
    [NeZero n] (hζ : (primitiveRoots n F.Carrier).Nonempty) (ε : rootsOfUnity n F.Carrier →* ℂˣ),
    δ.bisector.IsFair P → δ.EtaExtends n →
      ∃ χ : SplittingCharacterFamily δ.incarnation n (complexHilbertPairing F n hζ ε),
        χ.toSplittingFunction.IsDistinguished

section LocalLGroup

open scoped CategoryTheory.MonObj

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
  {G : GroupScheme (Spec (CommRingCat.of F.Carrier))} [IsAffineHom G.X.hom]
  {P : SplitPinning G} {Q : WeylInvariantQuadraticForm P} {E : Type v} [Group E]
  {𝔈 : LatticeDatum P Q E} {n : ℕ} [NeZero n] {hζ : (primitiveRoots n F.Carrier).Nonempty}
  {ε : rootsOfUnity n F.Carrier →* ℂˣ}

/-- The splitting `W_F → ᴸG` of the L-group extension induced by a splitting family
(Gan–Gao, Theorem 6.6 (iii)). -/
def SplittingCharacterFamily.localLGroupSplitting
    (χ : SplittingCharacterFamily 𝔈 n (complexHilbertPairing F n hζ ε)) :
    (localLGroupExtension F 𝔈 n hζ ε).Splitting :=
  Dual.pushoutPullbackSplitting (fundamentalExtension 𝔈 n (complexHilbertPairing F n hζ ε))
    (fundamentalExtension_central 𝔈 n (complexHilbertPairing F n hζ ε))
    (dualCentreCharacter Q n) (weilPowerClass F n) χ.splitting

/-- The induced splitting agrees with the canonical splitting over `W_{F,n}`. -/
theorem SplittingCharacterFamily.localLGroupSplitting_ker
    (χ : SplittingCharacterFamily 𝔈 n (complexHilbertPairing F n hζ ε))
    (w : (weilPowerClass F n).ker) :
    χ.localLGroupSplitting F w = localLGroupKerSplitting F 𝔈 n hζ ε w :=
  Dual.pushoutPullbackSplitting_ker _ _ _ _ χ.splitting w

/-- The isomorphism `G^∨ × W_F ≅ ᴸG`, `(g, w) ↦ g · s(w)`, induced by a splitting family
(Gan–Gao, Theorem 6.6 (iii)). -/
def SplittingCharacterFamily.localLGroupEquiv
    (χ : SplittingCharacterFamily 𝔈 n (complexHilbertPairing F n hζ ε)) :
    DualGroupPoints Q n × Weil.Local.localWeilGroup F ≃* LocalLGroup F 𝔈 n hζ ε :=
  Dual.pushoutPullbackProdEquiv (fundamentalExtension 𝔈 n (complexHilbertPairing F n hζ ε))
    (fundamentalExtension_central 𝔈 n (complexHilbertPairing F n hζ ε))
    (dualCentreCharacter Q n) (weilPowerClass F n) χ.splitting

theorem SplittingCharacterFamily.localLGroupEquiv_apply
    (χ : SplittingCharacterFamily 𝔈 n (complexHilbertPairing F n hζ ε))
    (g : DualGroupPoints Q n) (w : Weil.Local.localWeilGroup F) :
    χ.localLGroupEquiv F (g, w) =
      (localLGroupExtension F 𝔈 n hζ ε).inl g * χ.localLGroupSplitting F w :=
  rfl

end LocalLGroup

end Langlands.Covering.BrylinskiDeligne
