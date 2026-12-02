import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.Representation.Category.Twist

/-! # Weak equivalence of genuine representations of covers of `GL_r`

Kaplan, Lapid and Zou, Definition 4.2: two irreducible genuine representations of a cover are
weakly equivalent when one is isomorphic to the twist of the other by `χ ∘ det ∘ p` for a
character `χ` of `Fˣ` with `χ ^ n = 1`, where `p` is the projection to `GL_r(F)`. The relation
is defined here for any topological group `G` with a coefficient map `ι : A →* G` and a
continuous homomorphism `p : G →* GL_r(F)` that is trivial on the coefficients; this covers the
covered standard Levi subgroups (`kpLeviProjection`) and the whole cover (`projection σ`). The
relation is defined on all genuine smooth representations; `KPIrrTwistClass` is the set of
classes of irreducible ones. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uA uG uV uF

section Generic

variable {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G]
  (ι : A →* G) (ε : FaithfulCoefficientCharacter A)

namespace GenuineSmoothRep

/-- Twisting by an open-kernel character that is trivial on the coefficients keeps the genuine
coefficient action. The underlying smooth representation is the Library's `SmoothRep.twist`. -/
def twistFunctor (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) (hχι : ∀ a, χ (ι a) = 1) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uG, uV} ι ε :=
  (genuineSmoothProperty ι ε).lift
    ((genuineSmoothProperty ι ε).ι ⋙ SmoothRep.twistFunctor χ hχ) (fun V a v => by
      change ((χ (ι a) : ℂˣ) : ℂ) • V.obj.representation (ι a) v = (ε.val a : ℂ) • v
      rw [hχι, Units.val_one, one_smul]
      exact V.property a v)

@[simp]
theorem twistFunctor_obj_representation (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G))
    (hχι : ∀ a, χ (ι a) = 1) (V : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    ((twistFunctor ι ε χ hχ hχι).obj V).obj.representation =
      Langlands.twist χ V.obj.representation := rfl

end GenuineSmoothRep

end Generic

section DeterminantCharacter

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {G : Type uG} [Group G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F)

/-- The character `g ↦ χ (det (p g))` of `G`, for a character `χ` of `Fˣ`. -/
def kpDeterminantCharacter (χ : Fˣ →* ℂˣ) : G →* ℂˣ :=
  χ.comp (determinant.comp p)

@[simp]
theorem kpDeterminantCharacter_apply (χ : Fˣ →* ℂˣ) (g : G) :
    kpDeterminantCharacter p χ g = χ (determinant (p g)) := rfl

/-- The character is trivial on the coefficients when `p` is. -/
theorem kpDeterminantCharacter_coefficient (hpι : ∀ a, p (ι a) = 1) (χ : Fˣ →* ℂˣ) (a : A) :
    kpDeterminantCharacter p χ (ι a) = 1 := by
  rw [kpDeterminantCharacter_apply, hpι, map_one, map_one]

/-- If `χ ^ n = 1`, the character is trivial on the inverse image under `p` of the matrices whose
determinant is an `n`-th power. -/
theorem comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter (n : ℕ) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ x, χ x ^ n = 1) :
    (determinantPowerSubgroup n r F).comap p ≤ (kpDeterminantCharacter p χ).ker := by
  intro g hg
  obtain ⟨a, ha⟩ := (mem_determinantPowerSubgroup n r (p g)).mp hg
  rw [MonoidHom.mem_ker, kpDeterminantCharacter_apply, ← ha, map_pow, hχ]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace G]

/-- If `p` is continuous and `χ ^ n = 1` with `n` invertible in `F`, the kernel of
`χ ∘ det ∘ p` is open: it is the inverse image under `p` of the kernel of `χ ∘ det`, which
contains the open subgroup of matrices whose determinant is an `n`-th power. -/
theorem isOpen_ker_kpDeterminantCharacter (hp : Continuous p) (n : ℕ) (hn : (n : F) ≠ 0)
    (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) :
    IsOpen ((kpDeterminantCharacter p χ).ker : Set G) := by
  have hK : IsOpen (((χ.comp determinant).ker : Subgroup (GeneralLinear r F)) :
      Set (GeneralLinear r F)) := by
    refine Subgroup.isOpen_of_openSubgroup _ (U := determinantPowerOpenSubgroup n hn r) ?_
    intro g hg
    obtain ⟨a, ha⟩ := (mem_determinantPowerSubgroup n r g).mp hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← ha, map_pow, hχ]
  exact hK.preimage hp

end DeterminantCharacter

section WeakEquivalence

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type uA} [CommGroup A] {G : Type uG} [Group G] [TopologicalSpace G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F) (hp : Continuous p) (hpι : ∀ a, p (ι a) = 1)
  (n : ℕ) (hn : (n : F) ≠ 0) (ε : FaithfulCoefficientCharacter A)

/-- The twist `π ↦ π χ` of Kaplan, Lapid and Zou, §4.1 (before Definition 4.2): twisting a
genuine smooth representation by `χ ∘ det ∘ p`, for a character `χ` of `Fˣ` with `χ ^ n = 1`. -/
def kpDeterminantTwist (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1) :
    GenuineSmoothRep.{uA, uG, uV} ι ε ⥤ GenuineSmoothRep.{uA, uG, uV} ι ε :=
  GenuineSmoothRep.twistFunctor ι ε (kpDeterminantCharacter p χ)
    (isOpen_ker_kpDeterminantCharacter p hp n hn χ hχ)
    (kpDeterminantCharacter_coefficient ι p hpι χ)

@[simp]
theorem kpDeterminantTwist_obj_representation (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1)
    (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    ((kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj π).obj.representation =
      Langlands.twist (kpDeterminantCharacter p χ) π.obj.representation := rfl

/-- Weak equivalence (Kaplan, Lapid and Zou, Definition 4.2): `π'` is isomorphic to the twist of
`π` by `χ ∘ det ∘ p` for some character `χ` of `Fˣ` with `χ ^ n = 1`. -/
def IsKPWeaklyEquivalent (π π' : GenuineSmoothRep.{uA, uG, uV} ι ε) : Prop :=
  ∃ (χ : Fˣ →* ℂˣ) (hχ : ∀ x, χ x ^ n = 1),
    Nonempty ((kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj π ≅ π')

/-- Isomorphic representations are weakly equivalent (take `χ = 1`). -/
theorem isKPWeaklyEquivalent_of_iso {π π' : GenuineSmoothRep.{uA, uG, uV} ι ε} (e : π ≅ π') :
    IsKPWeaklyEquivalent ι p hp hpι n hn ε π π' := by
  have h1 : ∀ x : Fˣ, (1 : Fˣ →* ℂˣ) x ^ n = 1 := fun x => by simp
  have hr : Langlands.twist (kpDeterminantCharacter p 1) π.obj.representation =
      π.obj.representation := by
    ext g v
    simp [Langlands.twist]
  refine ⟨1, h1, ⟨?_ ≪≫ e⟩⟩
  exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hr))

/-- Weak equivalence is an equivalence relation. -/
theorem isKPWeaklyEquivalent_equivalence :
    Equivalence (α := GenuineSmoothRep.{uA, uG, uV} ι ε)
      (IsKPWeaklyEquivalent ι p hp hpι n hn ε) := by
  refine ⟨fun π => isKPWeaklyEquivalent_of_iso ι p hp hpι n hn ε (Iso.refl π), ?_, ?_⟩
  · rintro π π' ⟨χ, hχ, ⟨e⟩⟩
    have hχ' : ∀ x, χ⁻¹ x ^ n = 1 := fun x => by
      rw [MonoidHom.inv_apply, inv_pow, hχ, inv_one]
    have hr : Langlands.twist (kpDeterminantCharacter p χ⁻¹)
        (Langlands.twist (kpDeterminantCharacter p χ) π.obj.representation) =
          π.obj.representation := by
      ext g v
      simp [Langlands.twist, smul_smul]
    refine ⟨χ⁻¹, hχ', ⟨(kpDeterminantTwist ι p hp hpι n hn ε χ⁻¹ hχ').mapIso e.symm ≪≫ ?_⟩⟩
    exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hr))
  · rintro π π' π'' ⟨χ, hχ, ⟨e⟩⟩ ⟨η, hη, ⟨e'⟩⟩
    have hηχ : ∀ x, (η * χ) x ^ n = 1 := fun x => by
      rw [MonoidHom.mul_apply, mul_pow, hη, hχ, one_mul]
    have hr : Langlands.twist (kpDeterminantCharacter p (η * χ)) π.obj.representation =
        Langlands.twist (kpDeterminantCharacter p η)
          (Langlands.twist (kpDeterminantCharacter p χ) π.obj.representation) := by
      ext g v
      simp [Langlands.twist, smul_smul]
    refine ⟨η * χ, hηχ, ⟨?_ ≪≫ (kpDeterminantTwist ι p hp hpι n hn ε η hη).mapIso e ≪≫ e'⟩⟩
    exact ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq hr))

/-- The irreducible genuine smooth representations (the objects whose isomorphism classes form
`Irr_ε` in Kaplan, Lapid and Zou). -/
abbrev KPIrreducibleGenuineRep :=
  {π : GenuineSmoothRep.{uA, uG, uV} ι ε // π.obj.IsIrreducible}

/-- Weak equivalence as a setoid on irreducible genuine smooth representations. -/
def kpWeakEquivalenceSetoid : Setoid (KPIrreducibleGenuineRep.{uA, uG, uV} ι ε) where
  r π π' := IsKPWeaklyEquivalent ι p hp hpι n hn ε π.1 π'.1
  iseqv := by
    obtain ⟨h1, h2, h3⟩ := isKPWeaklyEquivalent_equivalence.{uA, uG, uV} ι p hp hpι n hn ε
    exact ⟨fun π => h1 π.1, fun h => h2 h, fun h h' => h3 h h'⟩

/-- The weak equivalence classes of irreducible genuine representations: `Irr_{ε,∼}` in
Kaplan, Lapid and Zou, Definition 4.2. -/
def KPIrrTwistClass : Type _ :=
  Quotient (kpWeakEquivalenceSetoid.{uA, uG, uV} ι p hp hpι n hn ε)

end WeakEquivalence

section CoveredLevi

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The projection of the covered standard Levi to `GL_r(F)`. -/
def kpLeviProjection : leviPreimage B σ →* GeneralLinear r F :=
  (projection σ).comp (leviPreimage B σ).subtype

@[simp]
theorem kpLeviProjection_apply (g : leviPreimage B σ) :
    kpLeviProjection B σ g = projection σ g.val := rfl

/-- The projection of the covered Levi is trivial on the coefficients. -/
theorem kpLeviProjection_coefficient (a : A) :
    kpLeviProjection B σ (leviPreimageCoefficientInclusion B σ a) = 1 :=
  NormalizedTwoCocycle.Extension.projection_inl σ a

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The projection of the covered Levi is continuous for the topology of an open local
splitting. -/
theorem continuous_kpLeviProjection (D : LocalSplitData (projection σ)) :
    letI : TopologicalSpace σ.Extension := D.topology
    Continuous (kpLeviProjection B σ) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  exact D.continuous_projection.comp continuous_subtype_val

end CoveredLevi

end Langlands.KazhdanPatterson
