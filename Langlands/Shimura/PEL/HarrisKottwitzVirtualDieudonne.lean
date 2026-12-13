import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization
import Langlands.GroupScheme.Cartier.FiniteCartierDualExactnessProof
import Langlands.Geometry.FormalGroup.DieudonneTangentOfFinite

/-! # Transporting Serre duality to the specified virtual towers -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme.Cartier

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "W" => WittVector p k

private def towerIso {G H : Tower} (i : G.inclusions ≅ H.inclusions) : G ≅ H where
  hom := PDivisibleGroup.Hom.ofNaturalTransformation i.hom
  inv := PDivisibleGroup.Hom.ofNaturalTransformation i.inv
  hom_inv_id := Subtype.ext i.hom_inv_id
  inv_hom_id := Subtype.ext i.inv_hom_id

private def pullIso (D : DieudonneRealization p k) {G H : Tower} (i : G ≅ H) :
    (D.obj H).X ≃ₗ[W] (D.obj G).X where
  toLinearMap := (D.mapHom G H i.hom).val
  invFun := (D.mapHom H G i.inv).val
  left_inv x := by
    have h := D.map_comp _ _ _ i.inv i.hom
    rw [i.inv_hom_id, D.map_id] at h
    exact DFunLike.congr_fun h.symm x
  right_inv x := by
    have h := D.map_comp _ _ _ i.hom i.inv
    rw [i.hom_inv_id, D.map_id] at h
    exact DFunLike.congr_fun h.symm x

/-- Use the actual finite Cartier dual tower for a realization equipped with
cotangent comparison and natural Serre duality. -/
def ofDuality (D : DieudonneRealization p k) (hc : D.CompatibleWithCotangent)
    (hd : D.CompatibleWithDual) : VirtualDieudonne p k := by
  let T := hd.choose
  let α := hd.choose_spec.choose
  let e := hd.choose_spec.choose_spec.choose
  have he := hd.choose_spec.choose_spec.choose_spec.1
  have hn := hd.choose_spec.choose_spec.choose_spec.2
  let h := finiteCartierDualExactness.{0}
  let i (G : Tower) : T G ≅ G.dual h := towerIso (α G)
  refine { charP := inferInstance, perfect := inferInstance, exactness := h,
           realization := D, cotangent := hc, dual := fun G => (pullIso D (i G)).trans (e G),
           intertwines := ?_, natural := ?_ }
  · intro G
    have ht : (D.obj (G.dual h)).Intertwines (D.obj (T G)) (pullIso D (i G)).toLinearMap :=
      (D.mapHom _ _ (i G).hom).property
    constructor
    · intro x
      exact (congrArg (e G) (ht.1 x)).trans ((he G).1 (pullIso D (i G) x))
    · intro x
      exact (congrArg (e G) (ht.2 x)).trans ((he G).2 (pullIso D (i G) x))
  · intro G H f x
    let g := PDivisibleGroup.Hom.dual f h
    let t := (i H).hom ≫ g ≫ (i G).inv
    have ht : t ≫ (i G).hom = (i H).hom ≫ g := by
      simp [t]
    have heq : (D.mapHom (T H) (T G) t).val ((D.mapHom _ _ (i G).hom).val x) =
        (D.mapHom _ _ (i H).hom).val ((D.mapHom _ _ g).val x) := by
      have hh := congrArg (fun u => (D.mapHom (T H) (G.dual h) u).val) ht
      rw [D.map_comp _ _ _ t (i G).hom, D.map_comp _ _ _ (i H).hom g] at hh
      exact DFunLike.congr_fun hh x
    exact (congrArg (e H) heq.symm).trans (hn G H f (pullIso D (i G) x))

theorem ofDuality_realization (D : DieudonneRealization p k) (hc : D.CompatibleWithCotangent)
    (hd : D.CompatibleWithDual) : (ofDuality D hc hd).realization = D := rfl

/-- Finite Dieudonné theory suffices to obtain duality data for a virtual frame. -/
theorem nonempty_of_finite (hf : FiniteDieudonneStatement.{0}) :
    Nonempty (VirtualDieudonne p k) := by
  obtain ⟨D, hd, _, hc⟩ := pDivisibleDieudonneTangentOfFinite hf p
  exact ⟨ofDuality (D k) (hc k) (hd k)⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDieudonne
