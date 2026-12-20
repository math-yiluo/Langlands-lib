import Langlands.Ngo.Counting.LisseTrace
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyIrreducible
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Splitting a filtration of a lisse sheaf by irreducible local systems -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale Scheme.FiniteEtale LisseMonodromy

namespace Langlands.Ngo.Counting

attribute [local instance] Abelian.hasFiniteBiproducts

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k]
    (t : Spec (.of (AlgebraicClosure k)) ⟶ X)

/-- Split successive extensions in lisse sheaves, testing short exactness and
irreducibility in the adic category. -/
def LisseFactors (A B : LisseSheaf ℓ X) : Prop :=
  ∀ R : LisseSheaf ℓ X → LisseSheaf ℓ X → Prop,
    (∀ G : LisseSheaf ℓ X, IsZero G.obj → R G G) →
    (∀ G : LisseSheaf ℓ X, IsIrreducibleAdicLocalSystem G.obj → R G G) →
    (∀ P Q : ShortComplex (LisseSheaf ℓ X), (P.map (adicLisseSheaf ℓ X).ι).ShortExact →
      Q.Splitting → R P.X₁ Q.X₁ → R P.X₃ Q.X₃ → R P.X₂ Q.X₂) → R A B

theorem shortExact_lisseStalk (P : ShortComplex (LisseSheaf ℓ X))
    (hP : (P.map (adicLisseSheaf ℓ X).ι).ShortExact) :
    (P.map (lisseStalk ℓ t ⋙ WeilCoefficients.toModuleCat ℓ)).ShortExact := by
  let F := geometricStalkFunctor ℓ t ⋙ WeilCoefficients.toModuleCat ℓ
  have : PreservesFiniteLimits F := by unfold F geometricStalkFunctor; infer_instance
  have := hP.mono_f
  have := hP.epi_g
  exact ShortComplex.ShortExact.mk' (hP.exact.map_of_mono_of_preservesKernel F hP.mono_f inferInstance)
    (F.map_mono (P.map (adicLisseSheaf ℓ X).ι).f) (F.map_epi (P.map (adicLisseSheaf ℓ X).ι).g)

theorem lisseRank_add (P : ShortComplex (LisseSheaf ℓ X))
    (hP : (P.map (adicLisseSheaf ℓ X).ι).ShortExact) :
    Module.finrank (PadicAlgCl ℓ) (StalkSpace t P.X₂) =
      Module.finrank (PadicAlgCl ℓ) (StalkSpace t P.X₁) +
      Module.finrank (PadicAlgCl ℓ) (StalkSpace t P.X₃) := by
  let S := P.map (lisseStalk ℓ t ⋙ WeilCoefficients.toModuleCat ℓ)
  have : Module.Finite (PadicAlgCl ℓ) S.X₁ := inferInstanceAs (Module.Finite (PadicAlgCl ℓ) (StalkSpace t P.X₁))
  have : Module.Finite (PadicAlgCl ℓ) S.X₃ := inferInstanceAs (Module.Finite (PadicAlgCl ℓ) (StalkSpace t P.X₃))
  exact ModuleCat.free_shortExact_finrank_add (shortExact_lisseStalk t P hP) rfl rfl

private theorem lisseSum (A B : LisseSheaf ℓ X) :
    ∃ Q : ShortComplex (LisseSheaf ℓ X), Q.X₁ = A ∧ Q.X₃ = B ∧ Nonempty Q.Splitting := by
  let C : LisseSheaf ℓ X := ⟨A.obj ⊞ B.obj, IsAdicLisseSheaf.biprod A.property B.property⟩
  let Q := ShortComplex.mk (ObjectProperty.homMk biprod.inl : A ⟶ C)
    (ObjectProperty.homMk biprod.snd : C ⟶ B) (ObjectProperty.hom_ext _ biprod.inl_snd)
  refine ⟨Q, rfl, rfl, ⟨⟨ObjectProperty.homMk biprod.fst, ObjectProperty.homMk biprod.inr,
    ObjectProperty.hom_ext _ biprod.inl_fst, ObjectProperty.hom_ext _ biprod.inr_snd,
    ObjectProperty.hom_ext _ biprod.total⟩⟩⟩

include t in
theorem exists_lisseFactors [IrreducibleSpace X] (A : LisseSheaf ℓ X) :
    ∃ B, LisseFactors A B := by
  let rank (G : LisseSheaf ℓ X) := Module.finrank (PadicAlgCl ℓ) (StalkSpace t G)
  induction A using (measure rank).wf.induction with
  | h A ih =>
    by_cases hz : IsZero A.obj
    · exact ⟨A, fun _ z _ _ => z _ hz⟩
    obtain ⟨S, j, hj, hs⟩ := IsAdicLisseSheaf.exists_mono_isIrreducibleAdicLocalSystem A.property hz
    let L : LisseSheaf ℓ X := ⟨S, hs.1⟩
    let C : LisseSheaf ℓ X := ⟨cokernel j,
      (hs.1.kernel_cokernel_of_irreducibleSpace A.property j).2⟩
    let P := ShortComplex.mk (ObjectProperty.homMk j : L ⟶ A)
      (ObjectProperty.homMk (cokernel.π j) : A ⟶ C) (ObjectProperty.hom_ext _ (cokernel.condition j))
    have hp : (P.map (adicLisseSheaf ℓ X).ι).ShortExact := by
      change (ShortComplex.mk _ _ (cokernel.condition j)).ShortExact
      exact { exact := ShortComplex.exact_cokernel j }
    have hadd : rank A = rank L + rank C := lisseRank_add t P hp
    have hpos : rank L ≠ 0 := fun h ↦ hs.2.1
      ((hs.1.isZero_iff_finrank_geometricStalkFunctor_eq_zero t).mpr h)
    obtain ⟨D, hd⟩ := ih C (show rank C < rank A by omega)
    obtain ⟨Q, h₁, h₃, ⟨hq⟩⟩ := lisseSum L D
    refine ⟨Q.X₂, fun R z s e => e P Q hp hq ?_ ?_⟩
    · rw [h₁]
      exact s L hs
    · rw [h₃]
      exact hd R z s e

section Linear

variable {F U V W : Type*} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]

private theorem charpoly_intertwine (e : U ≃ₗ[F] V) (a : Module.End F U) (b : Module.End F V)
    (h : ∀ x, e (a x) = b (e x)) : a.charpoly = b.charpoly := by
  have he : e.conj a = b := by
    ext x
    change e (a (e.symm x)) = _
    rw [h, e.apply_symm_apply]
  rw [← he, LinearEquiv.charpoly_conj]

/-- Characteristic polynomials multiply along an equivariant short exact sequence. -/
theorem charpoly_shortExact (f : U →ₗ[F] V) (g : V →ₗ[F] W)
    (hf : Function.Injective f) (hg : Function.Surjective g) (h : Function.Exact f g)
    (a : Module.End F U) (b : Module.End F V) (c : Module.End F W)
    (ha : ∀ x, f (a x) = b (f x)) (hc : ∀ x, g (b x) = c (g x)) :
    b.charpoly = a.charpoly * c.charpoly := by
  have hb : LinearMap.ker g ≤ (LinearMap.ker g).comap b := by
    intro x hx
    change g (b x) = 0
    rw [hc, LinearMap.mem_ker.mp hx, map_zero]
  rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ b hb]
  congr 1
  · let e := (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h).symm)
    exact (charpoly_intertwine e a (b.restrict hb) (fun x => Subtype.ext (ha x))).symm
  · apply charpoly_intertwine (g.quotKerEquivOfSurjective hg)
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => exact hc x

end Linear

variable (M : LisseMonodromy ℓ X k)

theorem lisseCharpoly_mul (P : ShortComplex (LisseSheaf ℓ X))
    (hP : (P.map (adicLisseSheaf ℓ X).ι).ShortExact) (g : Aut (fiber t)) :
    (M.rep t P.X₂ g).charpoly = (M.rep t P.X₁ g).charpoly * (M.rep t P.X₃ g).charpoly := by
  have h := shortExact_lisseStalk t P hP
  exact charpoly_shortExact (lisseStalkMap t P.f) (lisseStalkMap t P.g)
    h.moduleCat_injective_f h.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact) _ _ _
    (M.rep_naturality t P.f g) (M.rep_naturality t P.g g)

private theorem semisimple_of_split (Q : ShortComplex (LisseSheaf ℓ X)) (s : Q.Splitting)
    (h₁ : Representation.IsSemisimpleRepresentation (M.rep t Q.X₁))
    (h₃ : Representation.IsSemisimpleRepresentation (M.rep t Q.X₃)) :
    Representation.IsSemisimpleRepresentation (M.rep t Q.X₂) := by
  have hs := FiniteRepresentation.isSemisimpleRepresentation_prod h₁ h₃
  let r := lisseStalkMap t s.r
  let p := lisseStalkMap t Q.g
  apply Langlands.Representation.isSemisimpleRepresentation_of_injective hs (r.prod p)
  · intro g v
    exact Prod.ext (M.rep_naturality t s.r g v) (M.rep_naturality t Q.g g v)
  · let F := lisseStalk ℓ t ⋙ WeilCoefficients.toModuleCat ℓ
    have h (x : StalkSpace t Q.X₂) :
        lisseStalkMap t Q.f (r x) + lisseStalkMap t s.s (p x) = x := by
      have h' := (s.map F).id
      exact congrArg (fun f => ModuleCat.Hom.hom f x) h'
    intro x y he
    have hr : r x = r y := congrArg Prod.fst he
    have hp : p x = p y := congrArg Prod.snd he
    exact (h x).symm.trans (by rw [hr, hp, h y])

theorem LisseFactors.lisseModel [IsLocallyNoetherian X] (hM : M.IsEquivalenceAt t)
    {A B : LisseSheaf ℓ X} (h : LisseFactors A B) : LisseModel M t A B := by
  apply h (LisseModel M t)
  · intro G hz
    have := subsingleton_stalkSpace_of_isZero t G hz
    refine ⟨monodromyAction_continuous M t G hM, ?_, fun _ => rfl⟩
    change Representation.IsSemisimpleRepresentation (M.rep t G)
    apply FiniteRepresentation.isSemisimpleRepresentation_of_forall
    intro S _
    ext x
    rw [Subsingleton.elim x 0]
    simp
  · intro G hi
    have := (hM.isIrreducibleAdicLocalSystem_iff G).mp hi
    refine ⟨monodromyAction_continuous M t G hM, ?_, fun _ => rfl⟩
    change Representation.IsSemisimpleRepresentation (M.rep t G)
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    infer_instance
  · intro P Q hp hq h₁ h₃
    refine ⟨monodromyAction_continuous M t Q.X₂ hM, semisimple_of_split t M Q hq h₁.2.1 h₃.2.1, ?_⟩
    intro g
    exact (lisseCharpoly_mul t M Q (hq.map (adicLisseSheaf ℓ X).ι).shortExact g).trans
      ((congrArg₂ (· * ·) (h₁.2.2 g) (h₃.2.2 g)).trans (lisseCharpoly_mul t M P hp g).symm)

end Langlands.Ngo.Counting
