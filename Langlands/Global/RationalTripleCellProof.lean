import Langlands.Global.RationalTripleCell
import Langlands.GroupScheme.Dynamic.RepresentedStructure

/-! # Rational points detected in the dynamic triple cell -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme Dynamic EisensteinGenericInjectivity

universe u

section

variable {S : Scheme.{u}} {G V Z U : GroupScheme S} (j : V ⟶ G) (k : Z ⟶ G) (i : U ⟶ G)
  {Y : Over S}

private theorem unique_factors [Mono (tripleCellMultiplication j k i)]
    {a a' : Y ⟶ V.X} {b b' : Y ⟶ Z.X} {c c' : Y ⟶ U.X}
    (h : (a ≫ j.hom.hom) * (b ≫ k.hom.hom) * (c ≫ i.hom.hom) =
      (a' ≫ j.hom.hom) * (b' ≫ k.hom.hom) * (c' ≫ i.hom.hom)) :
    a = a' ∧ b = b' ∧ c = c' := by
  have e : lift a (lift b c) = lift a' (lift b' c') := by
    apply (cancel_mono (tripleCellMultiplication j k i)).mp
    simpa only [lift_tripleCellMultiplication, mul_assoc] using h
  have e' := congrArg (fun z => z ≫ snd V.X (Z.X ⊗ U.X)) e
  simp only [lift_snd] at e'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [lift_fst] using congrArg (fun z => z ≫ fst V.X (Z.X ⊗ U.X)) e
  · simpa only [lift_fst] using congrArg (fun z => z ≫ fst Z.X U.X) e'
  · simpa only [lift_snd] using congrArg (fun z => z ≫ snd Z.X U.X) e'

private theorem undo_translations (χ : (Gm S).toGrp ⟶ G)
    (hk : (centralizer χ).IsRepresentedBy k) (hi : (unipotent χ).IsRepresentedBy i)
    (y : Y ⟶ V.X) (x : Y ⟶ U.X) (g r : Y ⟶ G.X) (hr : r ∈ (centralizer χ).carrier Y)
    (a : Y ⟶ V.X) (b : Y ⟶ Z.X) (c : Y ⟶ U.X)
    (h : (y ≫ j.hom.hom)⁻¹ * g * (x ≫ i.hom.hom) * r =
      (a ≫ j.hom.hom) * (b ≫ k.hom.hom) * (c ≫ i.hom.hom)) :
    ∃ w, w ≫ tripleCellMultiplication j k i = g := by
  have hc : c ≫ i.hom.hom ∈ (unipotent χ).carrier Y :=
    hi.2 ▸ SubgroupFunctor.mem_range.mpr ⟨c, rfl⟩
  have hconj := (Subgroup.mem_normalizer_iff.mp
    (centralizer_le_normalizer_unipotent χ Y hr) _).mp hc
  rw [← hi.2] at hconj
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp hconj
  rw [← hk.2] at hr
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hr
  refine ⟨lift (y * a) (lift (b * s⁻¹) (d * x⁻¹)), ?_⟩
  rw [lift_tripleCellMultiplication]
  simp only [MonObj.mul_comp, GrpObj.inv_comp, hs, hd]
  calc
    _ = (y ≫ j.hom.hom) * ((a ≫ j.hom.hom) * (b ≫ k.hom.hom) * (c ≫ i.hom.hom)) *
        r⁻¹ * (x ≫ i.hom.hom)⁻¹ := by group
    _ = g := by rw [← h]; group

end

variable {F : Type u} [Field F] [NumberField F]
local notation "B" => Spec (CommRingCat.of F)

omit [NumberField F] in
private theorem lift_from_completion {D E : Over B} (f : D ⟶ E) [IsOpenImmersion f.left]
    (g : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)) ⟶ E)
    (v : InfinitePlace F)
    (p : (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F v.Completion)) ⟶
      (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)))
    (h : ∃ w, w ≫ f = p ≫ g) : ∃ w, w ≫ f = g := by
  obtain ⟨w, hw⟩ := h
  have hr : Set.range g.left ⊆ Set.range f.left := by
    rintro _ ⟨x, rfl⟩
    let t := (⊥ : PrimeSpectrum v.Completion)
    refine ⟨w.left t, ?_⟩
    have e : w.left ≫ f.left = p.left ≫ g.left := congrArg Over.Hom.left hw
    change (w.left ≫ f.left) t = g.left x
    rw [e]
    exact congrArg g.left (Subsingleton.elim (α := PrimeSpectrum F) (p.left t) x)
  refine ⟨Over.homMk (IsOpenImmersion.lift f.left g.left hr) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w f, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]

private theorem rational_map_point {H G : GroupScheme B} (j : H ⟶ G)
    (x : RationalGroupPoints F H) :
    rational F G (x ≫ j.hom.hom) = map F H G j (rational F H x) :=
  DFunLike.congr_fun (rational_naturality F H j) x

private theorem rational_map_mem {H G : GroupScheme B} (j : H ⟶ G)
    (x : rationalSubgroup F H) : map F H G j x ∈ rationalSubgroup F G := by
  obtain ⟨z, hz⟩ := x.property
  exact ⟨z ≫ j.hom.hom, by rw [rational_map_point, hz]⟩

private theorem local_ray_mem {G : GroupScheme B} (χ : (Gm B).toGrp ⟶ G)
    (v : InfinitePlace F) (n : ℕ) :
    atInfinitePlace F G v ((ray F χ 1)⁻¹ ^ n) ∈
      (centralizer χ).carrier ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F v.Completion))) := by
  rw [map_pow, map_inv]
  apply pow_mem
  apply inv_mem
  apply range_le_centralizer χ
  exact SubgroupFunctor.mem_range.mpr ⟨atInfinitePlace F _ v (gmRayPoint F 1),
    (atPlace_map F _ χ (.inl v) (gmRayPoint F 1)).symm⟩

/-- Detection at one archimedean place of the rational cell parametrized by the
centralizer and the two rational unipotent subgroups. -/
theorem rationalTripleCell : RationalTripleCellStatement.{u} := by
  intro F _ _ G V Z U _ _ χ j k i hj hk hi
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom Z.X.hom := (Affine.isClosedSubgroup_of_isRepresentedBy_centralizer χ hk).isAffineHom
  have : IsAffine Z.X.left := isAffine_of_isAffineHom Z.X.hom
  have : IsOpenImmersion (tripleCellMultiplication j k i).left :=
    isOpenImmersion_tripleCellMultiplication χ hj hk hi
  have : Mono (tripleCellMultiplication j k i) := Over.mono_of_mono_left _
  let φ : RationalGroupPoints F Z × rationalSubgroup F V × rationalSubgroup F U →
      rationalSubgroup F G := fun p =>
    ⟨(map F V G j p.2.1)⁻¹ * map F Z G k (rational F Z p.1) * map F U G i p.2.2,
      mul_mem (mul_mem (inv_mem (rational_map_mem j p.2.1))
        (rational_map_mem k ⟨_, p.1, rfl⟩)) (rational_map_mem i p.2.2)⟩
  refine ⟨φ, ?_, fun _ _ _ => rfl, ?_⟩
  · rintro ⟨t, y, x⟩ ⟨t', y', x'⟩ he
    have e := congrArg Subtype.val he
    change (map F V G j y)⁻¹ * map F Z G k (rational F Z t) * map F U G i x =
      (map F V G j y')⁻¹ * map F Z G k (rational F Z t') * map F U G i x' at e
    rw [← map_inv, ← map_inv] at e
    obtain ⟨ey, et, ex⟩ := unique_factors j k i (Y := (algSpec (CommRingCat.of F)).obj
      (op (CommAlgCat.of F (AdeleRing (𝓞 F) F)))) (a := y.val⁻¹) (a' := y'.val⁻¹)
      (b := rational F Z t) (b' := rational F Z t') (c := x.val) (c' := x'.val) e
    exact Prod.ext (rational_injective F Z et) (Prod.ext (Subtype.ext (inv_injective ey)) (Subtype.ext ex))
  · rintro v n g y x ⟨a, b, c, h⟩
    obtain ⟨g₀, hg₀⟩ := g.property
    rw [map_mul, map_mul, map_mul, map_inv] at h
    have hy : atInfinitePlace F G v (map F V G j y) =
        V.affinePointsTarget j (CommAlgCat.of F v.Completion) (atInfinitePlace F V v y) :=
      atPlace_map F V j (.inl v) y
    have hx : atInfinitePlace F G v (map F U G i x) =
        U.affinePointsTarget i (CommAlgCat.of F v.Completion) (atInfinitePlace F U v x) :=
      atPlace_map F U i (.inl v) x
    rw [hy, hx] at h
    have hloc := undo_translations j k i χ hk hi (atInfinitePlace F V v y)
      (atInfinitePlace F U v x) (atInfinitePlace F G v g.val) _ (local_ray_mem χ v n) a b c h
    rw [← hg₀] at hloc
    let p := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (adeleProjection F (.inl v))).op ≫
      (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Algebra.ofId F (AdeleRing (𝓞 F) F))).op
    have hp : p ≫ g₀ = atInfinitePlace F G v (rational F G g₀) := by
      dsimp only [p]
      rw [Category.assoc]
      rfl
    obtain ⟨w, hw⟩ := lift_from_completion (tripleCellMultiplication j k i) g₀ v p
      (hloc.imp fun _ he => he.trans hp.symm)
    let A := w ≫ fst V.X (Z.X ⊗ U.X)
    let L := w ≫ snd V.X (Z.X ⊗ U.X)
    let T := L ≫ fst Z.X U.X
    let C := L ≫ snd Z.X U.X
    have factors : (A ≫ j.hom.hom) * (T ≫ k.hom.hom) * (C ≫ i.hom.hom) = g₀ := by
      rw [mul_assoc, ← lift_tripleCellMultiplication]
      simpa only [A, T, C, L, lift_comp_fst_snd] using hw
    refine ⟨(T, ⟨rational F V A⁻¹, A⁻¹, rfl⟩, ⟨rational F U C, C, rfl⟩), Subtype.ext ?_⟩
    change (map F V G j (rational F V A⁻¹))⁻¹ * map F Z G k (rational F Z T) *
      map F U G i (rational F U C) = g.val
    rw [map_inv, map_inv, inv_inv, ← rational_map_point, ← rational_map_point,
      ← rational_map_point, ← map_mul, ← map_mul, factors, hg₀]

end Langlands.Global.AdelicGroupPoints
