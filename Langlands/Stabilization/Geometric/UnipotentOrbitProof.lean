import Langlands.Stabilization.Geometric.UnipotentOrbit
import Langlands.Stabilization.Geometric.Descent.OrbitalSemisimple
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit

/-! # Detecting unipotent representatives by the semisimple class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

section Field

variable {F : Type u} [Field F] [CharZero F] {C : Component F}

theorem Component.Unipotent.conj {x : C.points} (hx : C.Unipotent x) (h : C.points) :
    C.Unipotent (MulAut.conj h x) := by
  have hh := hx.map (D := C) (C.G.innerIso h).hom
  simpa only [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self,
    MulAut.conj_apply] using hh

variable {M : MultipleGroup F}

theorem CentralTorus.embed_injective (Z : CentralTorus M) (i : M.Index) :
    Function.Injective (rationalPoints.map (Z.embed i)) := by
  let : IsClosedImmersion (Z.embed i).hom.hom.left := Z.closed i
  let : Mono (Z.embed i).hom.hom := Over.mono_of_mono_left _
  exact fun _ _ h => (cancel_mono (Z.embed i).hom.hom).mp h

end Field

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentralTorus

private theorem semisimplePart_one {j : G.Indices S}
    {x : G.ComponentPoints S j}
    (hu : ∀ v : S, ((G.localGroup v.val).component (j v)).Unipotent (x v)) :
    JordanPair G j x 1 :=
  fun v => (hu v).hasSemisimplePart_one

end GlobalCentralTorus

open GlobalCentralTorus

theorem unipotentOrbit : UnipotentOrbitStatement.{u} := by
  intro F _ _ G Z ζ S T D
  constructor
  · intro c
    obtain ⟨j, x, s, hc, hd, hs⟩ := D.orbitalPart c
    have hmem : (⟨j, s.val⟩ : G.Points S) ∈ (D.semisimple (D.orbital c)).val := by
      rw [hd]
      exact ⟨1, 1, by simp⟩
    change Z.IsIdentityClass (Z.domain S) (D.semisimple (D.orbital c)).val ↔ _
    rw [isIdentityClass_iff_mem_range hmem]
    change s.val ∈ (Z.embedAt S j).range ↔ _
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨j, s⁻¹ * x, ?_, ?_⟩
      · rw [hc]
        refine ⟨z⁻¹, 1, ?_⟩
        simp [hz]
      · intro v
        obtain ⟨_, u, hu, _, he⟩ := hs v
        change ((G.localGroup v.val).component (j v)).Unipotent ((s.val v)⁻¹ * x.val v)
        rwa [he, inv_mul_cancel_left]
    · rintro ⟨i, y, hy, hu⟩
      apply (isIdentityClass_iff_mem_range hmem).mp
      have h1 : (⟨i, 1⟩ : G.Points S) ∈ (D.semisimple (D.orbital c)).val :=
        (D.orbitalPart c).mem_iff.mpr ⟨y.val, hy, semisimplePart_one hu⟩
      exact (isIdentityClass_iff_mem_range h1).mpr (Subgroup.one_mem _)
  · intro j x hx z h
    constructor
    · intro hv
      have hp := (semisimplePart_one (j := j) (x := x) hx).translate z h
      have he := hp.unique (semisimplePart_one hv)
      apply Z.embedAt_injective S j
      simpa only [map_one, mul_one] using he
    · rintro rfl
      rw [map_one, one_mul]
      exact fun v => (hx v).conj (h v)

end Langlands.Stabilization.Geometric
