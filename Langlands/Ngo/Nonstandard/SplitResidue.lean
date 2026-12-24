import Langlands.Ngo.Nonstandard.ResidueSemisimple
import Langlands.Ngo.Nonstandard.SupportProjector
import Langlands.Ngo.Nonstandard.IntermediateCaps
import Langlands.Geometry.Perverse.FiniteLengthProof
import WeilConjectures.SixFunctors.ProEtale.Adic.Retract

/-! # Generic residue representations of split perverse sheaves -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}

/-- Local freeness of ordinary cohomology passes to a retract in the heart. -/
theorem lisseCohomology_retract {K L : Heart ℓ U} (r : Retract L K)
    (hl : LisseCohomology ℓ K.obj) : LisseCohomology ℓ L.obj := by
  intro m
  let E := adicSheafEquivCondensedMod ℓ U
  let t := r.map ((heart ℓ U).ι ⋙ ordinary ℓ U m ⋙ E.inverse)
  have h := IsAdicLisseSheaf.of_retract t (isAdicLisseSheaf_inverse_obj_of_isLocallyFree (hl m))
  exact IsLocallyFree.of_iso (E.counitIso.app _) h.isLocallyFree

attribute [local instance] heartStalkAdditive

variable [TopologicalSpace.NoetherianSpace U] (b : U) (m : ℤ)

/-- Residue Galois action on one ordinary stalk of a perverse sheaf. -/
abbrev heartResidueRepresentation (K : Heart ℓ U) :
    Representation (PadicAlgCl ℓ) (ResidueGalois U b) (stalkSpace ℓ K.obj b m) :=
  residueRepresentation b ((ordinary ℓ U m).obj K.obj)

lemma heartResidueRepresentation_map {K L : Heart ℓ U} (p : K ⟶ L) (σ : ResidueGalois U b)
    (z : stalkSpace ℓ K.obj b m) :
    (heartStalk ℓ b m).map p (heartResidueRepresentation b m K σ z) =
      heartResidueRepresentation b m L σ ((heartStalk ℓ b m).map p z) :=
  residueRepresentation_map b ((ordinary ℓ U m).map p.hom) σ z

lemma heartResidueRepresentation_semisimple_of_zero {K : Heart ℓ U} (hz : IsZero K) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m K) := by
  have : Subsingleton (stalkSpace ℓ K.obj b m) :=
    ModuleCat.isZero_iff_subsingleton.mp ((heartStalk ℓ b m).map_isZero hz)
  apply FiniteRepresentation.isSemisimpleRepresentation_of_forall
  intro S _
  ext x
  rw [Subsingleton.elim x 0]
  simp

lemma heartResidueRepresentation_semisimple_of_retract {K L : Heart ℓ U} (r : Retract L K)
    (h : Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m K)) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m L) := by
  apply Langlands.Representation.isSemisimpleRepresentation_of_injective h
    ((heartStalk ℓ b m).map r.i).hom (heartResidueRepresentation_map b m r.i)
  apply Function.LeftInverse.injective (g := ((heartStalk ℓ b m).map r.r).hom)
  exact fun x => congrArg (fun f => ModuleCat.Hom.hom f x) (r.map (heartStalk ℓ b m)).retract

lemma heartResidueRepresentation_semisimple_of_splitting {S : ShortComplex (Heart ℓ U)}
    (s : S.Splitting)
    (h₁ : Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m S.X₁))
    (h₃ : Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m S.X₃)) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m S.X₂) := by
  let F := heartStalk ℓ b m
  let r := (F.map s.r).hom
  let p := (F.map S.g).hom
  apply Langlands.Representation.isSemisimpleRepresentation_of_injective
    (FiniteRepresentation.isSemisimpleRepresentation_prod h₁ h₃) (r.prod p)
  · intro σ z
    exact Prod.ext (heartResidueRepresentation_map b m s.r σ z)
      (heartResidueRepresentation_map b m S.g σ z)
  · have h (z : stalkSpace ℓ S.X₂.obj b m) : F.map S.f (r z) + F.map s.s (p z) = z :=
      congrArg (fun f => ModuleCat.Hom.hom f z) (s.map F).id
    intro x y he
    have hr : r x = r y := congrArg Prod.fst he
    have hp : p x = p y := congrArg Prod.snd he
    exact (h x).symm.trans (by rw [hr, hp, h y])

/-- For an additive functor into the heart, semisimplicity of the residue action can
be tested on the images of simple retracts of a split finite length object. -/
theorem SplitSubobjects.semisimple_image {C : Type*} [Category* C] [Abelian C]
    (len : LengthInduction C) (F : C ⥤ Heart ℓ U) [F.Additive] {K : C}
    (h : SplitSubobjects K)
    (hs : ∀ (T : C) [Simple T], Retract T K →
      Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m (F.obj T))) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation b m (F.obj K)) := by
  refine len (fun X => Retract X K → Representation.IsSemisimpleRepresentation
    (heartResidueRepresentation b m (F.obj X))) ?_ (fun T ht => hs T) ?_ ?_ K (Retract.refl K)
  · exact fun _ hz _ => heartResidueRepresentation_semisimple_of_zero b m (F.map_isZero hz)
  · intro X Y e hx r
    exact heartResidueRepresentation_semisimple_of_retract b m ((Retract.ofIso e.symm).map F)
      (hx ((Retract.ofIso e).trans r))
  · intro S ex h₁ h₃ r
    have := ex.mono_f
    have := (h.of_mono r.i) _ S.f inferInstance
    let s := ShortComplex.Splitting.ofExactOfRetraction S ex.exact
      (retraction S.f) (IsSplitMono.id _) ex.epi_g
    let t₁ : Retract S.X₁ S.X₂ := ⟨S.f, s.r, s.f_r⟩
    let t₃ : Retract S.X₃ S.X₂ := ⟨s.s, S.g, s.s_g⟩
    exact heartResidueRepresentation_semisimple_of_splitting b m (s.map F)
      (h₁ (t₁.trans r)) (h₃ (t₃.trans r))

variable {k : Type u} [Field k] [IsAffine U] [IrreducibleSpace U]
    [IsLocallyNoetherian U] [IsRegular U]

/-- Generic semisimplicity for a split perverse sheaf with lisse cohomology. -/
theorem heartResidueRepresentation_semisimple_of_split (hk : IsFiniteOrGeometric k)
    (hne : ringChar k ≠ ℓ) (a : U ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (d : ℕ) [SmoothOfRelativeDimension d a] (hb : IsGenericPoint b Set.univ)
    (K : Heart ℓ U) (h : SplitSubobjects K) (hl : LisseCohomology ℓ K.obj) :
    Representation.IsSemisimpleRepresentation (heartResidueRepresentation b (-(d : ℤ)) K) := by
  let := abelianMiddle k hk ℓ hne U a
  refine h.semisimple_image b (-(d : ℤ)) (finiteLength k hk ℓ hne U a) (𝟭 _) ?_
  intro T ht r
  exact residueRepresentation_semisimple_of_simple hk hne a d b hb T (lisseCohomology_retract r hl)

end Langlands.Ngo.Nonstandard
