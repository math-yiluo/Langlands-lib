import Mathlib.CategoryTheory.Galois.Topology
import WeilConjectures.Mathlib.CategoryTheory.Galois.Prorepresentability

/-! # A test for density on finite Galois objects -/

noncomputable section
set_option autoImplicit false

open CategoryTheory PreGaloisCategory Topology

namespace Langlands.Ngo.Counting

universe u v

variable {C : Type u} [Category.{v} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{v})
  [FiberFunctor F]

/-- Test density by matching the image of one point at a time, allowing
all Galois objects. -/
theorem dense_iff_galois_evaluation (s : Set (Aut F)) :
    Dense s ↔ ∀ (X : C) [IsGalois X] (a : F.obj X) (g : Aut F), ∃ h ∈ s, h • a = g • a := by
  rw [dense_iff_inter_open]
  constructor
  · intro hd X _ a g
    have hc : Continuous (fun h : Aut F => h • a) := continuous_id.smul continuous_const
    have ho := (isOpen_discrete ({g • a} : Set (F.obj X))).preimage hc
    obtain ⟨h, h1, h2⟩ := hd _ ho ⟨g, rfl⟩
    exact ⟨h, h2, h1⟩
  · rintro ht U hu ⟨g, hg⟩
    have hU : {z : Aut F | g * z ∈ U} ∈ 𝓝 (1 : Aut F) :=
      (hu.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hg)
    obtain ⟨X, _, hX⟩ := (nhds_one_has_basis_stabilizers F).mem_iff.mp hU
    obtain ⟨h, hs, he⟩ := ht X.obj X.pt g
    have hm : g⁻¹ * h ∈ MulAction.stabilizer (Aut F) X.pt := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
    have : g * (g⁻¹ * h) ∈ U := hX hm
    exact ⟨h, by simpa using this, hs⟩

variable {ι : Type*} (G : ι → C ⥤ FintypeCat.{v}) [∀ i, FiberFunctor (G i)]
  (f : ∀ i, Aut (G i))

/-- All transports of a family of automorphisms to the base fiber functor. -/
def transportedClasses : Set (Aut F) :=
  {g | ∃ (i : ι) (τ : G i ≅ F), g = Aut.of (τ.symm ≪≫ (f i).asIso ≪≫ τ)}

/-- A deck transformation is realized if one member of the family acts
as that transformation at a point of the corresponding fiber. -/
def RealizesDeckTransformations : Prop :=
  ∀ (X : C) [IsGalois X] (r : Aut X), ∃ (i : ι) (z : (G i).obj X), f i • z = r • z

private theorem path_through (i : ι) (X : C) [IsGalois X] (a : F.obj X) (z : (G i).obj X) :
    ∃ τ : G i ≅ F, τ.hom.app X z = a := by
  obtain ⟨e⟩ := nonempty_iso_of_fiberFunctor (G i) F
  obtain ⟨g, hg⟩ := MulAction.IsPretransitive.exists_smul_eq (M := Aut F) (e.hom.app X z) a
  exact ⟨e ≪≫ g.asIso, hg⟩

omit [GaloisCategory C] [FiberFunctor F] [∀ i, FiberFunctor (G i)] in
private theorem transport_deck_iff (i : ι) (τ : G i ≅ F) (X : C) (a : F.obj X) (r : Aut X) :
    Aut.of (τ.symm ≪≫ (f i).asIso ≪≫ τ) • a = r • a ↔
    f i • (τ.inv.app X a) = r • (τ.inv.app X a) := by
  change τ.hom.app X (f i • (τ.inv.app X a)) = F.map r.asIso.hom a ↔
    _ = (G i).map r.asIso.hom (τ.inv.app X a)
  rw [← NatTrans.naturality_apply]
  exact (FintypeCat.equivEquivIso.symm (τ.app X)).eq_symm_apply.symm

theorem dense_transportedClasses_iff :
    Dense (transportedClasses F G f) ↔ RealizesDeckTransformations G f := by
  rw [dense_iff_galois_evaluation]
  constructor
  · intro h X _ r
    obtain ⟨a⟩ := nonempty_fiber_of_isConnected F X
    obtain ⟨g, hg⟩ := MulAction.IsPretransitive.exists_smul_eq (M := Aut F) a (r • a)
    obtain ⟨_, ⟨i, τ, rfl⟩, he⟩ := h X a g
    exact ⟨i, τ.inv.app X a, (transport_deck_iff F G f i τ X a r).mp (he.trans hg)⟩
  · intro h X _ a g
    obtain ⟨r, hr⟩ := MulAction.IsPretransitive.exists_smul_eq (M := Aut X) a (g • a)
    obtain ⟨i, z, hz⟩ := h X r
    obtain ⟨τ, hτ⟩ := path_through F G i X a z
    refine ⟨_, ⟨i, τ, rfl⟩, Eq.trans ?_ hr⟩
    apply (transport_deck_iff F G f i τ X a r).mpr
    have he : τ.inv.app X (τ.hom.app X z) = z :=
      (FintypeCat.equivEquivIso.symm (τ.app X)).symm_apply_apply z
    rwa [← hτ, he]

end Langlands.Ngo.Counting
