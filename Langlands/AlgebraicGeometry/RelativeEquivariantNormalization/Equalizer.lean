import Langlands.AlgebraicGeometry.RelativeEquivariantNormalization

/-! # An equalizer criterion for relative equivariant normalization moduli -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme (SchemeAction)

universe u

namespace Langlands.AlgebraicGeometry.RelativeEquivariantNormalization

variable {Y X A B C R E : Scheme.{u}} {q : Y ⟶ X} {x : X ⟶ A} {W : GroupScheme X}
    {ρ : SchemeAction W (Over.mk q)} {p : B ⟶ A} {d : C ⟶ A} {c : R ⟶ A}

/-- For every ordinary family classified by a map to `B`, factoring that map
through `i` is equivalent to existence of an action lifting `ρ` on the family. -/
def IsLiftLocus (ρ : SchemeAction W (Over.mk q)) (N : NormalizationFamily (q ≫ x) p)
    (i : E ⟶ B) : Prop :=
  ∀ (S : Scheme.{u}) (a : S ⟶ A) (M : NormalizationFamily (q ≫ x) a)
    (t : S ⟶ B) (v : M.Z ⟶ N.Z), M.IsCartesian N t v →
      ((∃ s : S ⟶ E, s ≫ i = t) ↔ ∃ L : RelativeEquivariantNormalization x ρ a, L.family = M)

/-- For two schemes bijective over `A` on geometric points, the equalizer of
two maps over `A` is again bijective on those points, and it is closed if
the target is separated over `A`. -/
theorem closed_equalizer {f g : B ⟶ C} (hf : f ≫ d = p) (hg : g ≫ d = p)
    [IsSeparated d] (hp : BijectiveOnGeometricPoints p) (hd : BijectiveOnGeometricPoints d) :
    ∃ (E : Scheme.{u}) (i : E ⟶ B), IsClosedImmersion i ∧ i ≫ f = i ≫ g ∧
      (∀ (R : Scheme.{u}) (r : R ⟶ B), r ≫ f = r ≫ g → ∃ t : R ⟶ E, t ≫ i = r) ∧
      BijectiveOnGeometricPoints (i ≫ p) := by
  let F : Over.mk p ⟶ Over.mk d := Over.homMk f hf
  let G : Over.mk p ⟶ Over.mk d := Over.homMk g hg
  let i := (equalizer.ι F G).left
  have : IsSeparated (Over.mk d).hom := ‹IsSeparated d›
  have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (equalizer.ι F G).left)
  have lift : ∀ (R : Scheme.{u}) (r : R ⟶ B), r ≫ f = r ≫ g →
      ∃ t : R ⟶ (equalizer F G).left, t ≫ i = r := by
    intro R r hr
    let r' : Over.mk (r ≫ p) ⟶ Over.mk p := Over.homMk r (by rfl)
    have e : r' ≫ F = r' ≫ G := by ext1; exact hr
    exact ⟨(equalizer.lift r' e).left, congrArg (fun k => k.left) (equalizer.lift_ι r' e)⟩
  refine ⟨_, i, hi, congrArg (fun k => k.left) (equalizer.condition F G), lift, ?_⟩
  intro K _ _
  constructor
  · intro t u htu
    apply (cancel_mono i).mp
    apply (hp K).injective
    simpa only [Category.assoc] using htu
  · intro a
    obtain ⟨r, hr⟩ := (hp K).surjective a
    have heq : r ≫ f = r ≫ g := by
      apply (hd K).injective
      simp only [Category.assoc, hf, hg]
    obtain ⟨t, ht⟩ := lift _ r heq
    exact ⟨t, by change t ≫ i ≫ p = a; rw [← Category.assoc, ht]; exact hr⟩

private theorem lift_cartesian {N : NormalizationFamily (q ≫ x) p}
    {M : NormalizationFamily (q ≫ x) c} {i : E ⟶ B}
    {P : NormalizationFamily (q ≫ x) (i ≫ p)} {u : P.Z ⟶ N.Z} (hu : P.IsCartesian N i u)
    {t : R ⟶ E} {v : M.Z ⟶ N.Z} (hv : M.IsCartesian N (t ≫ i) v) :
    ∃ w : M.Z ⟶ P.Z, M.IsCartesian P t w := by
  obtain ⟨ht, hy, hsq⟩ := hv
  have he : v ≫ N.proj = (M.proj ≫ t) ≫ i := by rw [hsq.w, Category.assoc]
  obtain ⟨_, hub, husq⟩ := hu
  refine ⟨husq.lift v (M.proj ≫ t) he, by rwa [← Category.assoc], ?_, hsq.of_right' husq⟩
  rw [← hub, ← Category.assoc, IsPullback.lift_fst, hy]

variable {N : NormalizationFamily (q ≫ x) p} {i : E ⟶ B}
    {P : RelativeEquivariantNormalization x ρ (i ≫ p)} {u : P.family.Z ⟶ N.Z}

private theorem unique_cartesian [Mono i] (hN : N.IsUniversal)
    (hu : P.family.IsCartesian N i u) {M : RelativeEquivariantNormalization x ρ c}
    {t t' : R ⟶ E} {w w' : M.family.Z ⟶ P.family.Z}
    (hw : M.IsCartesian P t w) (hw' : M.IsCartesian P t' w') : (t, w) = (t', w') := by
  have comp : ∀ (r : R ⟶ E) (v : M.family.Z ⟶ P.family.Z), M.IsCartesian P r v →
      M.family.IsCartesian N (r ≫ i) (v ≫ u) := by
    intro r v hv
    refine ⟨by rw [Category.assoc, hv.1.1], ?_, hv.1.2.2.paste_horiz hu.2.2⟩
    rw [Category.assoc, hu.2.1, hv.1.2.1]
  have heq : (t ≫ i, w ≫ u) = (t' ≫ i, w' ≫ u) :=
    (hN.2 _ _ M.family).unique (comp _ _ hw) (comp _ _ hw')
  have ht : t = t' := (cancel_mono i).mp (congrArg Prod.fst heq)
  apply Prod.ext ht
  apply hu.2.2.hom_ext
  · exact congrArg Prod.snd heq
  · exact hw.1.2.2.w.trans (by rw [ht, hw'.1.2.2.w])

/-- A classifying map comparison gives a lift locus at its equalizer. -/
theorem IsLiftLocus.of_equalizer {f g : B ⟶ C}
    (he : i ≫ f = i ≫ g)
    (hl : ∀ (R : Scheme.{u}) (r : R ⟶ B), r ≫ f = r ≫ g → ∃ t : R ⟶ E, t ≫ i = r)
    (criterion : ∀ (S : Scheme.{u}) (a : S ⟶ A) (M : NormalizationFamily (q ≫ x) a)
        (t : S ⟶ B) (v : M.Z ⟶ N.Z), M.IsCartesian N t v →
          (t ≫ f = t ≫ g ↔ ∃ L : RelativeEquivariantNormalization x ρ a, L.family = M)) :
    IsLiftLocus ρ N i := by
  intro S a M t v hv
  rw [← criterion _ _ M t v hv]
  refine ⟨?_, hl _ t⟩
  rintro ⟨s, rfl⟩
  rw [Category.assoc, he, Category.assoc]

/-- A monomorphic lift locus carries a universal equivariant family when
cartesian arrows automatically respect the lifted actions. -/
theorem IsLiftLocus.exists_universal [Mono i] (h : IsLiftLocus ρ N i) (hN : N.IsUniversal)
    (respect : ∀ (S T : Scheme.{u}) (a : S ⟶ A) (b : T ⟶ A)
        (L : RelativeEquivariantNormalization x ρ a) (L' : RelativeEquivariantNormalization x ρ b)
        (t : S ⟶ T) (v : L.family.Z ⟶ L'.family.Z),
        L.family.IsCartesian L'.family t v → L.IsCartesian L' t v) :
    ∃ P : RelativeEquivariantNormalization x ρ (i ≫ p), P.IsUniversal := by
  have equip : ∀ (R : Scheme.{u}) (a : R ⟶ A) (t : R ⟶ B), t ≫ p = a → (∃ s : R ⟶ E, s ≫ i = t) →
      ∃ (M : RelativeEquivariantNormalization x ρ a) (v : M.family.Z ⟶ N.Z),
        M.family.IsCartesian N t v := by
    rintro R a t rfl ht
    obtain ⟨F, v, hv⟩ := hN.1 _ t
    obtain ⟨M, rfl⟩ := (h _ _ F t v hv).mp ht
    exact ⟨M, v, hv⟩
  obtain ⟨P, u, hu⟩ := equip _ _ i rfl ⟨𝟙 E, Category.id_comp _⟩
  refine ⟨P, ?_, ?_⟩
  · intro R t
    obtain ⟨M, v, hv⟩ := equip R (t ≫ i ≫ p) (t ≫ i) (Category.assoc ..) ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := lift_cartesian hu hv
    exact ⟨M, w, respect _ _ _ _ M P t w hw⟩
  · intro R a M
    obtain ⟨⟨r, v⟩, hv, _⟩ := hN.2 _ _ M.family
    obtain ⟨t, rfl⟩ := (h _ _ M.family r v hv).mpr ⟨M, rfl⟩
    obtain ⟨w, hw⟩ := lift_cartesian hu hv
    have hw' := respect _ _ _ _ M P t w hw
    exact ⟨(t, w), hw', fun ⟨_, _⟩ h => unique_cartesian hN hu h hw'⟩

end Langlands.AlgebraicGeometry.RelativeEquivariantNormalization
