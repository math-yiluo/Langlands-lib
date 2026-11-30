import Langlands.BushnellKutzko.IntertwiningTransport

/-! # Transport of intertwining spaces along an injective homomorphism

The linear form of `selfIntertwines_comp_mulEquiv_iff`: if an injective homomorphism
`φ : G → H` carries a subgroup `J` isomorphically onto a subgroup `K`, the intertwining space
of a representation `ρ` of `K` at `φ x` is the intertwining space at `x` of `ρ` pulled back to
`J`, with the same underlying linear maps.
-/

noncomputable section

namespace Langlands.BushnellKutzko

variable {G H W : Type*} [Group G] [Group H] [AddCommGroup W] [Module ℂ W]
  {J : Subgroup G} {K : Subgroup H}

/-- Transport of the intertwining space along an injective homomorphism carrying `J`
isomorphically onto `K`. Both directions keep the underlying linear map. -/
def intertwiningSpaceTransport (φ : G →* H) (hφ : Function.Injective φ)
    (e : J ≃* K) (he : ∀ j : J, (e j : H) = φ (j : G))
    (ρ : Representation ℂ K W) (x : G) :
    intertwiningSpace (ρ.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) x ≃ₗ[ℂ]
      intertwiningSpace ρ ρ (φ x) where
  toFun S := ⟨S.toLinearMap, fun d' => by
    have hconj (g : G) : φ (x * g * x⁻¹) = φ x * φ g * (φ x)⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    let k : J := e.symm ⟨(d' : H), d'.2.2⟩
    have hk : φ (k : G) = (d' : H) := by
      rw [← he, e.apply_symm_apply]
    let k' : J := e.symm ⟨φ x * (d' : H) * (φ x)⁻¹, d'.2.1⟩
    have hk' : φ (k' : G) = φ x * (d' : H) * (φ x)⁻¹ := by
      rw [← he, e.apply_symm_apply]
    have hkk' : x * (k : G) * x⁻¹ = (k' : G) := hφ (by rw [hconj, hk, hk'])
    let d : intertwiningDomain J J x := ⟨(k : G), by
      rw [mem_intertwiningDomain, hkk']
      exact ⟨k'.2, k.2⟩⟩
    have h := S.isIntertwining' d
    have h1 : e (intertwiningDomainConj J J x d) = intertwiningDomainConj K K (φ x) d' :=
      Subtype.ext (by
        rw [he]
        change φ (x * (k : G) * x⁻¹) = φ x * (d' : H) * (φ x)⁻¹
        rw [hconj, hk])
    have h2 : e (intertwiningDomainIncl J J x d) = intertwiningDomainIncl K K (φ x) d' :=
      Subtype.ext (by
        rw [he]
        exact hk)
    change S.toLinearMap ∘ₗ ρ (intertwiningDomainConj K K (φ x) d') =
      ρ (intertwiningDomainIncl K K (φ x) d') ∘ₗ S.toLinearMap
    rw [← h1, ← h2]
    exact h⟩
  invFun T := ⟨T.toLinearMap, fun d => by
    have hconj (g : G) : φ (x * g * x⁻¹) = φ x * φ g * (φ x)⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    have hmem : φ (d : G) ∈ intertwiningDomain K K (φ x) := by
      rw [mem_intertwiningDomain, ← hconj]
      constructor
      · have h1 := (e ⟨x * (d : G) * x⁻¹, d.2.1⟩).2
        rwa [he] at h1
      · have h1 := (e ⟨(d : G), d.2.2⟩).2
        rwa [he] at h1
    have h := T.isIntertwining' ⟨φ (d : G), hmem⟩
    have h1 : e (intertwiningDomainConj J J x d) =
        intertwiningDomainConj K K (φ x) ⟨φ (d : G), hmem⟩ :=
      Subtype.ext (by
        rw [he]
        exact hconj _)
    have h2 : e (intertwiningDomainIncl J J x d) =
        intertwiningDomainIncl K K (φ x) ⟨φ (d : G), hmem⟩ :=
      Subtype.ext (he _)
    change T.toLinearMap ∘ₗ ρ (e (intertwiningDomainConj J J x d)) =
      ρ (e (intertwiningDomainIncl J J x d)) ∘ₗ T.toLinearMap
    rw [h1, h2]
    exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end Langlands.BushnellKutzko
