import Langlands.AlgebraicGeometry.IndSchemePresentation
import Langlands.AlgebraicGeometry.OpenCoverDimension
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! # Computing ind-scheme dimension with integral affine tests -/

noncomputable section
set_option autoImplicit false

universe u v w

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order

namespace Langlands.IndSchemePresentation

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
  {G : CommAlgCat.{u} k ⥤ Type w} {A : CommAlgCat.{u} k}

/-- The element defines a monomorphism from the functor represented by `Spec A`. -/
def IsMonicFamily (x : F.obj A) : Prop :=
  ∀ B : CommAlgCat.{u} k, Function.Injective (fun f : A ⟶ B => F.map f x)

private theorem affineTest (X : Over (Spec k)) [IsAffine X.left] :
    ∃ A : CommAlgCat.{u} k, Nonempty (X ≅ (algSpec k).obj (op A)) := by
  let : X.left.Over (Spec k) := ⟨X.hom⟩
  exact ⟨CommAlgCat.of k Γ(X.left, ⊤), ⟨X.left.isoSpec.asOver (Spec k)⟩⟩

private theorem mono_of_injective {X Y : Over (Spec k)} (i : X ⟶ Y)
    (hi : ∀ B : CommAlgCat.{u} k, Function.Injective
      (fun x : (algSpec k).obj (op B) ⟶ X => x ≫ i)) : Mono i := by
  constructor
  intro T x y h
  apply Over.OverMorphism.ext
  apply T.left.affineCover.hom_ext
  intro a
  let U := Over.mk (T.left.affineCover.f a ≫ T.hom)
  let j : U ⟶ T := Over.homMk (T.left.affineCover.f a)
  have : IsAffine U.left := inferInstanceAs (IsAffine (T.left.affineCover.X a))
  obtain ⟨B, ⟨e⟩⟩ := affineTest U
  have he : j ≫ x = j ≫ y := by
    apply (cancel_epi e.inv).mp
    apply hi B
    simp only [Category.assoc, h]
  exact congrArg (fun z => z.left) he

/-- A monomorphism of schemes is injective and preserves specialization chains. -/
theorem topologicalKrullDim_le_of_mono {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let := specializationOrder X
  let := specializationOrder Y
  have hm : Monotone f := fun _ _ h => Specializes.map h f.continuous
  exact (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).le.trans
    ((krullDim_le_of_strictMono _ (hm.strictMono_of_injective f.injective)).trans
      (krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).ge)

theorem IsMonicFamily.ringKrullDim_le {x : F.obj A} (hx : IsMonicFamily (F := F) x)
    (P : IndSchemePresentation (k := k) F) : ringKrullDim A ≤ P.dim := by
  obtain ⟨n, t, rfl⟩ := P.exhaustive A x
  have : Mono t := by
    apply mono_of_injective
    intro B a b hab
    obtain ⟨a, rfl⟩ := (algSpec k).map_surjective a
    obtain ⟨b, rfl⟩ := (algSpec k).map_surjective b
    have h : a.unop = b.unop := by
      apply hx B
      change F.map a.unop (P.points n A t) = F.map b.unop (P.points n A t)
      rw [P.natural, P.natural]
      exact congrArg (P.points n B) hab
    exact congrArg (algSpec k).map (Quiver.Hom.unop_inj h)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (topologicalKrullDim_le_of_mono t.left).trans (le_iSup (fun m => topologicalKrullDim (P.X m).left) n)

theorem isMonicFamily_points (P : IndSchemePresentation (k := k) F)
    (n : ℕ) (t : (algSpec k).obj (op A) ⟶ P.X n) [Mono t] :
    IsMonicFamily (F := F) (P.points n A t) := by
  intro B a b h
  change F.map a (P.points n A t) = F.map b (P.points n A t) at h
  rw [P.natural, P.natural] at h
  exact Quiver.Hom.op_inj ((algSpec k).map_injective ((cancel_mono t).mp (P.injective n B h)))

theorem IsMonicFamily.map {x : F.obj A} (hx : IsMonicFamily (F := F) x)
    {B : CommAlgCat.{u} k} (f : A ⟶ B) [Epi f] : IsMonicFamily (F := F) (F.map f x) := by
  intro C g h e
  apply (cancel_epi f).mp
  apply hx C
  change F.map (f ≫ g) x = F.map (f ≫ h) x
  rw [F.map_comp, F.map_comp]
  exact e

private theorem stage_le (P : IndSchemePresentation (k := k) F) (n : ℕ) (d : WithBot ℕ∞)
    (h : ∀ (A : CommAlgCat.{u} k) (x : F.obj A), IsMonicFamily (F := F) x → ringKrullDim A ≤ d) :
    topologicalKrullDim (P.X n).left ≤ d := by
  let X := P.X n
  let U (i : X.left.affineCover.I₀) := (X.left.affineCover.f i).opensRange
  have hc (x : X.left) : ∃ i, x ∈ U i := by
    obtain ⟨i, y, rfl⟩ := X.left.affineCover.exists_eq x
    exact ⟨i, y, rfl⟩
  rw [Langlands.AlgebraicGeometry.SchemeFiberGeometry.topologicalKrullDim_eq_iSup_openCover U hc]
  refine iSup_le fun i => ?_
  let T := Over.mk (X.left.affineCover.f i ≫ X.hom)
  let j : T ⟶ X := Over.homMk (X.left.affineCover.f i)
  have : Mono j := by
    have : Mono j.left := inferInstanceAs (Mono (X.left.affineCover.f i))
    exact Over.mono_of_mono_left _
  have : IsAffine T.left := inferInstanceAs (IsAffine (X.left.affineCover.X i))
  obtain ⟨A, ⟨e⟩⟩ := affineTest T
  have hA := h A _ (P.isMonicFamily_points n (e.inv ≫ j))
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hA
  let g := (X.left.affineCover.f i).isOpenEmbedding.isEmbedding.toHomeomorph
  let q := ((Over.forget _).mapIso e).hom.homeomorph
  exact (IsHomeomorph.topologicalKrullDim_eq _ g.isHomeomorph).ge.trans
    ((IsHomeomorph.topologicalKrullDim_eq _ q.isHomeomorph).le.trans hA)

/-- To bound the dimension it suffices to test families parametrized by integral
schemes and monic on all affine tests. The converse needs no finite type hypothesis. -/
theorem dim_le_iff (P : IndSchemePresentation (k := k) F) (d : WithBot ℕ∞) :
    P.dim ≤ d ↔ ∀ (A : CommAlgCat.{u} k) [IsDomain A] (x : F.obj A),
      IsMonicFamily (F := F) x → ringKrullDim A ≤ d := by
  constructor
  · exact fun h _ _ _ hx => (hx.ringKrullDim_le P).trans h
  intro h
  refine iSup_le fun n => stage_le P n d ?_
  intro A x hx
  rw [ringKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun p => ?_
  let e : PrimeSpectrum (A ⧸ p.asIdeal) ≃o Set.Ici p :=
    p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus
  have hp : ringKrullDim (A ⧸ p.asIdeal) = ↑(coheight p) :=
    (krullDim_eq_of_orderIso e).trans (coheight_eq_krullDim_Ici p).symm
  rw [← hp]
  let f : A ⟶ CommAlgCat.of k (A ⧸ p.asIdeal) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p.asIdeal)
  have : Epi f := ConcreteCategory.epi_of_surjective f Ideal.Quotient.mk_surjective
  exact h _ _ (hx.map f)

/-- Any transformation injective on every test gives a dimension inequality. -/
theorem dim_le_of_injective (P : IndSchemePresentation (k := k) F)
    (Q : IndSchemePresentation (k := k) G) (i : ∀ A, F.obj A → G.obj A)
    (hi : ∀ A, Function.Injective (i A))
    (hn : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : F.obj A), i B (F.map f x) = G.map f (i A x)) :
    P.dim ≤ Q.dim := by
  rw [dim_le_iff]
  intro A _ x hx
  have hy : IsMonicFamily (F := G) (i A x) := by
    intro B a b hab
    apply hx B
    apply hi B
    change G.map a (i A x) = G.map b (i A x) at hab
    rw [← hn, ← hn] at hab
    exact hab
  exact hy.ringKrullDim_le Q

/-- The dimension only depends on the functor, up to natural equivalence. -/
theorem dim_eq_of_equiv (P : IndSchemePresentation (k := k) F)
    (Q : IndSchemePresentation (k := k) G) (e : ∀ A, F.obj A ≃ G.obj A)
    (hn : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : F.obj A), e B (F.map f x) = G.map f (e A x)) :
    P.dim = Q.dim := by
  refine le_antisymm (dim_le_of_injective P Q (fun A => e A) (fun A => (e A).injective) hn)
    (dim_le_of_injective Q P (fun A => (e A).symm) (fun A => (e A).symm.injective) ?_)
  intro A B f x
  apply (e B).injective
  rw [Equiv.apply_symm_apply, hn, Equiv.apply_symm_apply]

theorem dim_eq (P Q : IndSchemePresentation (k := k) F) : P.dim = Q.dim :=
  dim_eq_of_equiv P Q (fun _ => Equiv.refl _) (fun _ _ => rfl)

variable (Y : Over (Spec k)) (e : ∀ A : CommAlgCat.{u} k, ((algSpec k).obj (op A) ⟶ Y) ≃ F.obj A)
  (hn : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : (algSpec k).obj (op A) ⟶ Y),
    F.map f (e A x) = e B ((algSpec k).map f.op ≫ x))

/-- A scheme representing the functor gives a constant presentation. -/
def ofScheme : IndSchemePresentation (k := k) F where
  X _ := Y
  step _ := 𝟙 _
  closed _ := by change IsClosedImmersion (𝟙 Y.left); infer_instance
  points _ A := e A
  injective _ A := (e A).injective
  natural _ _ _ := hn
  compatible _ A x := congrArg (e A) (Category.comp_id x)
  exhaustive A x := ⟨0, (e A).symm x, (e A).apply_symm_apply x⟩

theorem dim_ofScheme :
    (ofScheme Y e hn).dim = topologicalKrullDim Y.left := by
  change (⨆ _ : ℕ, topologicalKrullDim Y.left) = _
  exact iSup_const

end Langlands.IndSchemePresentation
